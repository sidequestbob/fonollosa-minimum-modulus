import FormalReduction.SmallProof

/-!
Logical interface of the finite binary and lift checks. The split
is first placed at zero, so that one extra label is prescribed even
when that label is not a unit.
-/

namespace Research.Modulus.Small
open Finset

variable {N m : ℕ} {xs : List ℕ}

/-- A successful affine test gives equivalence to binary powers.
Only the inclusion from powers to the candidate list is tested. -/
theorem binaryTest_sound (card : (board N xs).card = xs.length)
    (large : 2^(xs.length-1) ≤ N) (h : binaryTest N xs = true) :
    AffineEquivalent (board N xs) (binaryCoins xs.length N) := by
  obtain ⟨y,_,hz⟩ := List.any_eq_true.mp h
  obtain ⟨z,_,hc⟩ := List.any_eq_true.mp hz
  let u := (z+N-y)%N
  change (Nat.gcd u N == 1 && (List.range xs.length).all
    (fun i => (u*(2^i-1)+y)%N ∈ xs)) = true at hc
  rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
  have unit : IsUnit (u : ZMod N) :=
    (ZMod.isUnit_iff_coprime u N).mpr (Nat.coprime_iff_gcd_eq_one.mpr hc.1)
  apply AffineEquivalent.symm
  refine ⟨u,(y : ZMod N)-u,unit,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp ht
    refine mem_board.mpr ⟨(u*(2^i-1)+y)%N,of_decide_eq_true (hc.2 i (List.mem_range.mpr hi)),?_⟩
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_pow i 2 (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [card_image_of_injective _ (affine_injective unit _),binaryCoins_card_of_large large,card]

theorem choices_complete {f : ℕ → ℕ} (choice : ∀ x, f x = x ∨ f x = x+m) :
    xs.map f ∈ choices m xs := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [choices,List.map_cons]
    refine List.mem_flatMap.mpr ⟨xs.map f,ih,?_⟩
    rcases choice x with h | h <;> simp [h]

variable [NeZero m] {A : Finset (ZMod (2*m))}

/-- If zero splits to both 0 and m, every other residue has an
available representative after m is erased. -/
theorem representative_exists (zero : 0 ∈ A) {x : ℕ}
    (mem : (x : ZMod m) ∈ A.image (foldMap m)) :
    (x : ZMod (2*m)) ∈ A.erase ↑m ∨ ((x+m : ℕ) : ZMod (2*m)) ∈ A.erase ↑m := by
  obtain ⟨y,hy,he⟩ := mem_image.mp mem
  obtain ⟨w,hw,e⟩ : ∃ w ∈ A.erase (m : ZMod (2*m)), foldMap m w = (x : ZMod m) := by
    by_cases h : y = m
    · subst y
      rw [map_natCast,ZMod.natCast_self] at he
      exact ⟨0,mem_erase.mpr ⟨half_ne_zero.symm,zero⟩,(map_zero _).trans he⟩
    · exact ⟨y,mem_erase.mpr ⟨h,hy⟩,he⟩
  rcases foldMap_kernel (w-(x : ZMod (2*m))) (by rw [map_sub,map_natCast,e,sub_self]) with e | e
  · left
    rwa [← sub_eq_zero.mp e]
  · right
    rw [Nat.cast_add,add_comm,← sub_eq_iff_eq_add.mp e]
    exact hw

/-- All valid lifts of a prescribed lower list pass the existential
guard. No assumption on which representatives were chosen is needed. -/
theorem liftTest_complete (hv : Valid A) (zero : 0 ∈ A)
    (down : board m xs = A.image (foldMap m)) (len : xs.length+1 = A.card)
    (nd : xs.Nodup) (bound : ∀ x ∈ xs, x < m) (mate : (m : ZMod (2*m)) ∈ A) :
    liftTest m xs = true := by
  let f (x : ℕ) := if (x : ZMod (2*m)) ∈ A.erase ↑m then x else x+m
  have options (x : ℕ) : f x = x ∨ f x = x+m := by unfold f; split <;> simp
  have reach (x : ℕ) (hx : x ∈ xs) : (f x : ZMod (2*m)) ∈ A.erase ↑m := by
    have mem : (x : ZMod m) ∈ A.image (foldMap m) := by
      rw [← down]
      exact mem_board.mpr ⟨x,hx,rfl⟩
    unfold f
    split
    · assumption
    · exact (representative_exists zero mem).resolve_left (by assumption)
  have project (x : ℕ) : (f x : ZMod m) = x := by
    rcases options x with h | h <;> simp [h]
  have mapped : (xs.map f).Nodup := by
    apply nd.map_on
    intro x hx y hy eq
    exact cast_inj bound hx hy (by rw [← project x,← project y,eq])
  have nd' : (m::xs.map f).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,mapped⟩
    intro mem
    obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
    exact (mem_erase.mp (reach x hx)).1 (congrArg Nat.cast e)
  have bound' (z : ℕ) (hz : z ∈ m::xs.map f) : z < 2*m := by
    rcases List.mem_cons.mp hz with h | hz
    · have := NeZero.pos m
      omega
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have := bound x hx
    rcases options x with h | h <;> omega
  have full : board (2*m) (m::xs.map f) = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_board.mp hz
      rcases List.mem_cons.mp ha with h | ha
      · rwa [h]
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        exact mem_of_mem_erase (reach x hx)
    · have nodup : ((m::xs.map f).map (Nat.cast : ℕ → ZMod (2*m))).Nodup :=
        nd'.map_on fun _ hx _ hy => cast_inj bound' hx hy
      rw [board,List.toFinset_card_of_nodup nodup,List.length_map,List.length_cons,
        List.length_map,len]
  exact List.any_eq_true.mpr ⟨xs.map f,choices_complete options,
    accepts_of_valid bound' nd' (full.symm ▸ hv)⟩

end Research.Modulus.Small
