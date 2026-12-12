import FormalReduction.Small

/-!
Soundness of the small-board search. Every valid board translated to
contain zero occurs in the searched lists. We only need necessity,
so the proof does not depend on converse directions for any filter.
-/

namespace Research.Modulus.Small
open Finset

variable {N : ℕ} {xs : List ℕ}

/-- The residues represented by the list. -/
def board (N : ℕ) (xs : List ℕ) : Finset (ZMod N) :=
  (xs.map Nat.cast).toFinset

theorem mem_board {x : ZMod N} : x ∈ board N xs ↔ ∃ a ∈ xs, (a : ZMod N) = x := by
  simp [board]

theorem board_mono {ys : List ℕ} (h : xs ⊆ ys) : board N xs ⊆ board N ys := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_board.mp hx
  exact mem_board.mpr ⟨a,h ha,rfl⟩

theorem cast_inj (bound : ∀ a ∈ xs, a < N) {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : (a : ZMod N) = b) : a = b := by
  have e := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (bound a ha),ZMod.val_natCast_of_lt (bound b hb)] at e

theorem shifts_eq (bound : ∀ a ∈ xs, a < N) (mask : ℕ) :
    shifts N mask xs = Witness.shifts mask (xs.map (Nat.cast : ℕ → ZMod N)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [shifts,List.map_cons,Witness.shifts,shiftMask,
      ZMod.val_natCast_of_lt (bound a List.mem_cons_self),
      ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))]

theorem layer_eq (bound : ∀ a ∈ xs, a < N) (k : ℕ) :
    layer N xs k = Witness.layer (xs.map (Nat.cast : ℕ → ZMod N)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [layer,Witness.layer,ih,shifts_eq bound]

variable [NeZero N]

/-- Every checked omission of a valid board must fail to reach the
total. Extra bits beyond the first period are safe because the
underlying witness lemma covers every bit position. -/
theorem accepts_of_valid (bound : ∀ a ∈ xs, a < N) (nd : xs.Nodup)
    (hv : Valid (board N xs)) : accepts N xs = true := by
  refine List.all_eq_true.mpr ?_
  intro a ha
  have eraseBound (b : ℕ) (hb : b ∈ xs.erase a) : b < N :=
    bound b (List.mem_of_mem_erase hb)
  rw [layer_eq eraseBound,Bool.not_eq_true']
  by_contra! h
  have hit := Bool.eq_true_of_not_eq_false h
  obtain ⟨w,length,allowed,total⟩ := Witness.layer_witness _ _ _ hit
  have mapnd : (xs.map (Nat.cast : ℕ → ZMod N)).Nodup :=
    nd.map_on fun _ hx _ hy => cast_inj bound hx hy
  have card : (board N xs).card = xs.length := by
    rw [board,List.toFinset_card_of_nodup mapnd,List.length_map]
  have sum : (board N xs).val.sum = (↑(xs.sum % N) : ZMod N) := by
    rw [board,List.toFinset_val,List.dedup_eq_self.mpr mapnd,Multiset.sum_coe,
      ZMod.natCast_mod,Nat.cast_list_sum]
  have within : ∀ x ∈ (↑w : Multiset (ZMod N)), x ∈ board N xs := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (allowed x (Multiset.mem_coe.mp hx))
    exact mem_board.mpr ⟨b,List.mem_of_mem_erase hb,rfl⟩
  have same := word_eq_of_valid hv within (by simpa [card])
    (by rw [Multiset.sum_coe,total,sum])
  have present : (a : ZMod N) ∈ w :=
    Multiset.mem_coe.mp (same.symm ▸ (mem_val.mpr (mem_board.mpr ⟨a,ha,rfl⟩)))
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (allowed _ present)
  have e : b = a := cast_inj bound (List.mem_of_mem_erase hb) ha eq
  exact nd.not_mem_erase (e ▸ hb)

/-- The increasing order ensures that each prefix extension is
examined by the search. Validity descends to each prefix. -/
theorem mem_anchored (bound : ∀ a ∈ xs, a < N) (pw : xs.Pairwise (· < ·))
    (zero : 0 ∈ xs) (hv : Valid (board N xs)) : xs ∈ anchored N (xs.length-1) := by
  induction xs using List.reverseRecOn with
  | nil => simp at zero
  | append_singleton pre x ih =>
    by_cases h : pre = []
    · subst pre
      simp at zero
      subst x
      simp [anchored]
    have xlt := bound x (by simp)
    have hlast := (List.pairwise_append.mp pw).2.2 _ (List.getLast_mem h) x (by simp)
    have zpre : 0 ∈ pre := by
      simp at zero
      rcases zero with hz | hz
      · exact hz
      · omega
    have sub : pre ⊆ pre ++ [x] := fun _ ha => List.mem_append_left _ ha
    have mem := ih (fun a ha => bound a (sub ha)) (List.pairwise_append.mp pw).1 zpre
      (valid_restrict hv (board_mono sub))
    have step : (pre ++ [x]).length-1 = pre.length-1+1 := by
      have pos := List.length_pos_iff.mpr h
      simp
      omega
    rw [step,anchored]
    refine List.mem_flatMap.mpr ⟨pre,mem,List.mem_filterMap.mpr ⟨x,?_,?_⟩⟩
    · rw [List.getLast?_eq_some_getLast h]
      simp only [Option.getD_some]
      refine List.mem_range'.mpr ⟨x-(pre.getLast h+1),by omega,?_⟩
      rw [one_mul]
      omega
    · simp [accepts_of_valid bound pw.nodup hv]

theorem anchored_representation {A : Finset (ZMod N)} (hv : Valid A) (zero : 0 ∈ A) :
    ∃ xs ∈ anchored N (A.card-1), board N xs = A ∧ xs.length = A.card ∧
      xs.Nodup ∧ ∀ x ∈ xs, x < N := by
  let S := A.image ZMod.val
  let xs := S.sort (· ≤ ·)
  have mem (x : ℕ) : x ∈ xs ↔ ∃ y ∈ A, y.val = x := by simp [xs,S]
  have eq : board N xs = A := by
    ext x
    rw [mem_board]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (mem n).mp hn
      simpa using hy
    · intro hx
      exact ⟨x.val,(mem _).mpr ⟨x,hx,rfl⟩,ZMod.natCast_zmod_val _⟩
  have length : xs.length = A.card := by
    rw [show xs = S.sort (· ≤ ·) from rfl,Finset.length_sort]
    exact card_image_of_injective _ (ZMod.val_injective N)
  have pw : xs.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have bound : ∀ x ∈ xs, x < N := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := (mem x).mp hx
    exact ZMod.val_lt _
  refine ⟨xs,?_,eq,length,pw.nodup,bound⟩
  rw [← length]
  exact mem_anchored bound pw ((mem _).mpr ⟨0,zero,ZMod.val_zero⟩) (eq.symm ▸ hv)

end Research.Modulus.Small
