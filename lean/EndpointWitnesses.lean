import ExchangePacking

namespace Research.Modulus.Witness

variable {N : ℕ} [NeZero N]

/-- Every set bit encodes a reachable residue. Larger bit positions may
    represent a second lift of the same residue. -/
def shifts (mask : ℕ) : List (ZMod N) → ℕ
  | [] => 0
  | a :: rest => (mask <<< a.val) ||| (mask >>> (N-a.val)) ||| shifts mask rest

def layer (coins : List (ZMod N)) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts (layer coins k) coins

theorem shifts_contains {mask : ℕ} {a x : ZMod N}
    (hx : mask.testBit x.val = true) (coins : List (ZMod N)) (ha : a ∈ coins) :
    (shifts mask coins).testBit (a+x).val = true := by
  induction coins with
  | nil => simp at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      simp only [shifts, Nat.testBit_or, Bool.or_eq_true]
      apply Or.inl
      by_cases small : a.val+x.val < N
      · left
        rw [ZMod.val_add_of_lt small, Nat.testBit_shiftLeft]
        simp [hx]
      · right
        have wrap := ZMod.val_add_val_of_le (a:=a) (b:=x) (by omega)
        have less := ZMod.val_lt a
        rw [Nat.testBit_shiftRight, show N-a.val+(a+x).val = x.val by omega]
        exact hx
    · simp only [shifts, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (ih h)

theorem layer_contains (coins w : List (ZMod N)) (hw : ∀ x ∈ w, x ∈ coins) :
    (layer coins w.length).testBit w.sum.val = true := by
  induction w with
  | nil => simp [layer]
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons, layer]
    apply shifts_contains (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))
    exact hw a List.mem_cons_self

private theorem shifts_witness {mask i : ℕ} (coins : List (ZMod N))
    (hit : (shifts mask coins).testBit i = true) :
    ∃ a ∈ coins, ∃ j : ℕ, mask.testBit j = true ∧ a + (j : ZMod N) = (i : ZMod N) := by
  induction coins with
  | nil => simp [shifts] at hit
  | cons a rest ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with (⟨hle, h⟩ | h) | h
    · refine ⟨a, List.mem_cons_self, i-a.val, h, ?_⟩
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
      abel
    · refine ⟨a, List.mem_cons_self, N-a.val+i, h, ?_⟩
      rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_zmod_val]
      simp
    · obtain ⟨b,hb,j,hj,he⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,j,hj,he⟩

/-- Every set bit, including one beyond the first period, has an actual word. -/
theorem layer_witness (coins : List (ZMod N)) (k i : ℕ)
    (hit : (layer coins k).testBit i = true) :
    ∃ w : List (ZMod N), w.length = k ∧ (∀ x ∈ w, x ∈ coins) ∧ w.sum = (i : ZMod N) := by
  induction k generalizing i with
  | zero =>
    have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst i
    exact ⟨[], rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,j,hj,he⟩ := shifts_witness coins hit
    obtain ⟨w,hw,hm,hs⟩ := ih j hj
    exact ⟨a::w, by simp [hw], by simpa using And.intro ha hm, by simpa [hs] using he⟩

theorem layer_iff (coins : List (ZMod N)) (k : ℕ) (s : ZMod N) :
    (layer coins k).testBit s.val = true ↔
      ∃ w : List (ZMod N), w.length = k ∧ (∀ x ∈ w, x ∈ coins) ∧ w.sum = s := by
  constructor
  · intro h
    simpa using layer_witness coins k s.val h
  · rintro ⟨w,rfl,hm,rfl⟩
    exact layer_contains coins w hm

/-- Reject every word omitting a specified label, at the exact prescribed length. -/
def omissions (board : List (ZMod N)) : Bool :=
  board.all (fun a => !(layer (board.erase a) board.length).testBit board.sum.val)

private theorem sum_distinct {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (f : α → R) {l : List α} (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hl
    simp [ha,ih hs]

private def word {α : Type*} (m : α → ℕ) : List α → List α
  | [] => []
  | a :: rest => List.replicate (m a) a ++ word m rest

private theorem word_length {α : Type*} (m : α → ℕ) (l : List α) :
    (word m l).length = (l.map m).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [word,ih]

private theorem word_sum {α : Type*} [AddCommMonoid α] (m : α → ℕ) (l : List α) :
    (word m l).sum = (l.map (fun x => m x • x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [word,ih]

private theorem word_mem {α : Type*} (m : α → ℕ) {l : List α} {x : α}
    (hx : x ∈ word m l) : x ∈ l ∧ 0 < m x := by
  induction l with
  | nil => simp [word] at hx
  | cons a l ih =>
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨hn,rfl⟩ := List.mem_replicate.mp h
      exact ⟨List.mem_cons_self, Nat.pos_of_ne_zero hn⟩
    · obtain ⟨hx,hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hx,hp⟩

theorem valid_of_omissions (board : List (ZMod N)) (distinct : board.Nodup)
    (guard : omissions board = true) : Valid board.toFinset := by
  intro m len total a ha
  have pos (x : ZMod N) (hx : x ∈ board.toFinset) : 1 ≤ m x := by
    by_contra! h
    have allowed (y : ZMod N) (hy : y ∈ word m board) : y ∈ board.erase x := by
      obtain ⟨inboard,nonzero⟩ := word_mem m hy
      have ne : y ≠ x := by rintro rfl; omega
      exact (List.mem_erase_of_ne ne).mpr inboard
    have present := layer_contains (board.erase x) (word m board) allowed
    have original := sum_distinct id distinct
    simp only [List.map_id_fun, id_eq] at original
    rw [word_length, sum_distinct m distinct, len, List.toFinset_card_of_nodup distinct,
      word_sum, sum_distinct _ distinct, total, ← original] at present
    have absent := List.all_eq_true.mp guard x (List.mem_toFinset.mp hx)
    simp [present] at absent
  have totalOnes : (∑ _x ∈ board.toFinset, (1:ℕ)) = ∑ x ∈ board.toFinset, m x := by
    simpa using len.symm
  exact ((Finset.sum_eq_sum_iff_of_le pos).mp totalOnes a ha).symm

/-- Anchored sums distinguish subsets of all labels other than the anchor. -/
theorem anchored_sum_injective {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) :
    (↑(A.erase a).powerset : Set (Finset (ZMod M))).InjOn
      (fun S => S.val.sum-S.card • a) := by
  classical
  let B := A.erase a
  let eval (S : Finset (ZMod M)) := S.val.sum-S.card • a
  have direction (S T : Finset (ZMod M)) (hs : S ⊆ B) (ht : T ⊆ B)
      (len : T.card ≤ S.card) (eq : eval S=eval T) : S=T := by
    let k := S.card-T.card
    have slots : k+T.card=S.card := Nat.sub_add_cancel len
    have mem : ∀ x ∈ T.val+Multiset.replicate k a, x ∈ A := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact Finset.mem_of_mem_erase (ht hx)
      · exact Multiset.eq_of_mem_replicate hx ▸ ha
    have length : (T.val+Multiset.replicate k a).card=S.val.card := by
      simpa [add_comm,Multiset.card_add] using slots
    have sum : (T.val+Multiset.replicate k a).sum=S.val.sum := by
      change S.val.sum-S.card • a=T.val.sum-T.card • a at eq
      rw [← slots,add_smul] at eq
      rw [Multiset.sum_add,Multiset.sum_replicate]
      abel_nf at eq ⊢
      linear_combination -eq
    have same := subword_eq_of_valid hv
      (Finset.val_le_iff.mpr (hs.trans (Finset.erase_subset a A))) mem length sum
    have non (U : Finset (ZMod M)) (h : U ⊆ B) : ∀ x ∈ U.val, x ≠ a :=
      fun x hx => (Finset.mem_erase.mp (h hx)).1
    have empty : (Multiset.replicate k a).filter (· ≠ a)=0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (Multiset.eq_of_mem_replicate hx))
    have same' := congrArg (fun w : Multiset (ZMod M) => w.filter (· ≠ a)) same
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr (non T ht),
      Multiset.filter_eq_self.mpr (non S hs),empty,add_zero] at same'
    exact Finset.val_inj.mp same'.symm
  have inj : (↑B.powerset : Set (Finset (ZMod M))).InjOn eval := by
    intro S hS T hT eq
    have hs := Finset.mem_powerset.mp hS
    have ht := Finset.mem_powerset.mp hT
    rcases le_total T.card S.card with h | h
    · exact direction S T hs ht h eq
    · exact (direction T S ht hs h eq.symm).symm
  exact inj

theorem subset_sum_floor {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) : 2^(A.card-1) ≤ M := by
  classical
  have bound := Finset.card_le_card_of_injOn (s:=(A.erase a).powerset) (t:=Finset.univ)
    _ (fun _ _ => Finset.mem_univ _) (anchored_sum_injective hv ha)
  simpa [Finset.card_erase_of_mem ha,ZMod.card] using bound

end Research.Modulus.Witness
