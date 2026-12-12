import FormalReduction.Affine

/-!
A doubling-stable set of at least three labels together with an
involution outside it has no valid antipodal lift.
-/

namespace Research.Modulus
open Finset

variable {N m : ℕ}

theorem lift_nonzero_involution [NeZero m] {x : ZMod (2*m)}
    (nonzero : foldMap m x ≠ 0) (order : foldMap m x + foldMap m x = 0) :
    x+x = (m : ZMod (2*m)) := by
  apply (foldMap_kernel (x+x) (by rwa [map_add])).resolve_left
  exact fun e => nonzero ((foldMap_eq_zero_iff x).mpr e)

/-- Replacing a squarefree four-letter subset by two doubled
labels contradicts validity, even if the replacing labels coincide. -/
theorem four_ne_double_double {A : Finset (ZMod N)} (hv : Valid A)
    {a b c d x y : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hx : x ∈ A) (hy : y ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a+b+c+d ≠ x+x+(y+y) := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,c,d}
  let w : Multiset (ZMod N) := {x,x,y,y}
  have nd : v.Nodup := by simp [v,hab,hac,had,hbc,hbd,hcd]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have within : ∀ z ∈ w, z ∈ A := by
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub within (by simp [v,w])
    (by simpa [w,v,add_assoc] using eq.symm)
  have impossible : w.Nodup := same ▸ nd
  simp [w] at impossible

/-- Two of at least three edges have the same error in the
two-element kernel. -/
theorem fold_error_collision [NeZero m] {C : Finset (ZMod m)} (size : 3 ≤ C.card)
    (d : ZMod m → ZMod (2*m)) (hd : ∀ x ∈ C, foldMap m (d x) = 0) :
    ∃ x ∈ C, ∃ y ∈ C, d x = d y ∧ x ≠ y := by
  by_contra! h
  have inj : Set.InjOn d ↑C := fun x hx y hy => h x hx y hy
  have sub : C.image d ⊆ {0,(m : ZMod (2*m))} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa using foldMap_kernel _ (hd x hx)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have le : ({0, (m : ZMod (2*m))} : Finset _).card ≤ 2 :=
    le_trans (card_insert_le _ _) (by simp)
  omega

/-- Splitting the involution would allow two cycle edges with
equal errors to replace two deleted antipodes. -/
theorem no_split_involution [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    (nonzero : foldMap m a ≠ 0) (order : foldMap m a + foldMap m a = 0)
    {C : Finset (ZMod m)} (outside : foldMap m a ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  have lifts : ∀ x ∈ C, ∃ y ∈ A, foldMap m y = x := fun _ hx => mem_image.mp (covered hx)
  choose! f hf he using lifts
  have closed (x) (hx : x ∈ C) : x+x ∈ C :=
    cycle ▸ mem_image_of_mem (fun z => z+z) hx
  have inj : Set.InjOn (fun x : ZMod m => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  let d := fun x => f x + f x - f (x+x)
  have err (x) (hx : x ∈ C) : foldMap m (d x) = 0 := by
    rw [show d x = f x + f x - f (x+x) from rfl, map_sub, map_add,
      he x hx, he _ (closed x hx), sub_self]
  obtain ⟨x,hx,y,hy,eq,ne⟩ := fold_error_collision size d err
  have collide : d x + d y = 0 := by
    rw [eq]
    exact (foldMap_eq_zero_iff _).mp (err y hy)
  have no (z) (hz : z ∈ C) : a ≠ f z ∧ a+m ≠ f z := by
    constructor
    · intro h
      exact outside (by rwa [h,he z hz])
    · intro h
      have eq := congrArg (foldMap m) h
      rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he z hz] at eq
      exact outside (eq.symm ▸ hz)
  have hxy : f (x+x) ≠ f (y+y) := by
    intro h
    have eq := congrArg (foldMap m) h
    rw [he _ (closed x hx), he _ (closed y hy)] at eq
    exact ne (inj hx hy eq)
  have dz : a+(a+m) = 0 := by
    rw [← add_assoc, lift_nonzero_involution nonzero order, half_add_half]
  apply four_ne_double_double hv ha hb (hf _ (closed x hx)) (hf _ (closed y hy))
    (hf x hx) (hf y hy) (by simpa using (half_ne_zero (m := m)))
    (no _ (closed x hx)).1 (no _ (closed y hy)).1
    (no _ (closed x hx)).2 (no _ (closed y hy)).2 hxy
  dsimp only [d] at collide
  rw [dz,zero_add]
  linear_combination -collide

/-- The sum of a union of affine doubling cycles is its size times
the center. This identity does not require the center to vanish. -/
theorem affine_cycle_sum {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D) :
    D.val.sum = D.card • c := by
  let f := fun x => x+x-c
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [show D.image f = D from cycle])
  have e := congrArg (fun Z : Finset (ZMod N) => ∑ x ∈ Z, x) (show D.image f = D from cycle)
  rw [sum_image inj] at e
  simp only [f, sum_sub_distrib, sum_add_distrib, sum_const] at e
  have val : D.val.sum = ∑ x ∈ D, x := by
    change _ = (D.val.map id).sum
    rw [Multiset.map_id]
  rw [val]
  exact add_left_cancel (sub_eq_iff_eq_add.mp e)

/-- Repeatedly split a label along an affine doubling cycle. Each
split increases the length by one and the sum by the center. -/
theorem affine_cycle_word {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D)
    {y : ZMod N} (hy : y ∈ D) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ D) ∧ w.card = k+1 ∧ w.sum = y + k • c := by
  induction k generalizing y with
  | zero => exact ⟨{y},by simpa,by simp,by simp⟩
  | succ k ih =>
    have hy' : y ∈ D.image (fun x => x+x-c) := by rwa [cycle]
    obtain ⟨x,hx,e⟩ := mem_image.mp hy'
    obtain ⟨w,within,len,total⟩ := ih hx
    refine ⟨x ::ₘ w,?_,by rw [Multiset.card_cons,len],?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact within z hz
    · rw [Multiset.sum_cons,total,add_nsmul,one_nsmul,← e]
      abel

/-- An affine doubling cycle with one opposite point and a separate
lift of the quotient involution supplies a repeated rival. -/
theorem affine_cycle_obstruction {A D : Finset (ZMod N)} {h c y t : ZMod N}
    (hv : Valid A) (inside : D ⊆ A) (size : 3 ≤ D.card)
    (cycle : D.image (fun x => x+x-c) = D) (order : c+c = 0)
    (hy : y ∈ D) (opp : y+h ∈ A) (out : y+h ∉ D)
    (ht : t ∈ A) (tout : t ∉ D) (diff : t ≠ y+h) (dt : t+t = h) : False := by
  let k := D.card - 2
  obtain ⟨w,hw,len,sum⟩ := affine_cycle_word cycle hy k
  have sk : D.val.sum = k • c := by
    rw [affine_cycle_sum cycle]
    calc
      D.card • c = (k+2) • c := by rw [show k+2 = D.card from Nat.sub_add_cancel (by omega)]
      _ = k • c := by rw [add_nsmul,two_nsmul,order,add_zero]
  let v := t ::ₘ (y+h) ::ₘ D.val
  let W := t ::ₘ t ::ₘ t ::ₘ w
  have nd : v.Nodup := by simp [v, diff, tout, out,D.nodup]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    simp only [v, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ht
    · exact opp
    · exact inside hx
  have within : ∀ x ∈ W, x ∈ A := by
    intro x hx
    simp [W] at hx
    rcases hx with rfl | hx
    · exact ht
    · exact inside (hw _ hx)
  have length : W.card = v.card := by
    simp only [W,v,Multiset.card_cons,len]
    change k+1+1+1+1 = D.card+1+1
    dsimp [k]
    omega
  have weight : W.sum = v.sum := by
    simp only [W,v,Multiset.sum_cons,sum,sk,← dt]
    abel
  have same := subword_eq_of_valid hv sub within length weight
  have impossible : W.Nodup := same ▸ nd
  simp [W] at impossible
/-- Restricting a valid board preserves validity. -/
theorem valid_restrict {A B : Finset (ZMod N)} (hv : Valid A) (sub : B ⊆ A) :
    Valid B := by
  intro f len total x hx
  let g := fun y => if y ∈ B then f y else 1
  have length : (∑ y ∈ A, g y) = A.card := by
    have one : (∑ y ∈ A \ B, g y) = (A \ B).card := by
      exact (sum_congr rfl fun y hy => if_neg (mem_sdiff.mp hy).2).trans (by simp)
    have inside : (∑ y ∈ B, g y) = B.card :=
      (sum_congr rfl fun y hy => if_pos hy).trans len
    rw [← sum_sdiff sub,one,inside,card_sdiff_add_card_eq_card sub]
  have sums : (∑ y ∈ A, g y • y) = ∑ y ∈ A, y := by
    rw [← sum_sdiff sub, ← sum_sdiff sub (f := fun z => z)]
    congr 1
    · exact sum_congr rfl fun y hy => by rw [show g y = 1 from if_neg (mem_sdiff.mp hy).2,one_smul]
    · rw [← total]
      exact sum_congr rfl fun y hy => by rw [show g y = f y from if_pos hy]
  simpa [g,hx] using hv g length sums x (sub hx)

/-- Restrict the lift to the full fibers above a stable set C. Its
first affine doubling image D is stable and maps bijectively to C. -/
theorem lift_partial_cycle [NeZero m] {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {C : Finset (ZMod m)} (mem : foldMap m a ∈ C)
    (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) :
    ∃ (c : ZMod (2*m)) (D : Finset (ZMod (2*m))), c+c = 0 ∧
      D ⊆ A ∧ D.image (fun x => x+x-c) = D ∧ D.image (foldMap m) = C ∧
        Set.InjOn (foldMap m) ↑D := by
  let E := A.filter (fun x => foldMap m x ∈ C)
  have EA : E ⊆ A := filter_subset _ _
  have proj : E.image (foldMap m) = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (covered hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have hn : ¬ DoubleInj E := by
    have a1 : a ∈ E := mem_filter.mpr ⟨ha,mem⟩
    have a2 : a+m ∈ E := mem_filter.mpr ⟨hb,by simp [mem]⟩
    intro h
    apply half_ne_zero (m := m)
    have he : a+m = a := h a2 a1 ((foldMap_eq_iff _ _).mp (by simp))
    exact add_left_cancel (he.trans (add_zero _).symm)
  have closed : ∀ x ∈ E.image (foldMap m), x+x-0 ∈ E.image (foldMap m) := by
    rw [proj]
    intro x hx
    rw [sub_zero]
    exact cycle ▸ mem_image_of_mem (fun z => z+z) hx
  obtain ⟨c,hc,stable⟩ := fold_lifts_closure (valid_restrict hv EA) hn closed
  let f := fun x => x+x-c
  let D := E.image f
  have de : D ⊆ E := image_subset_iff.mpr stable
  have dp : D.image (foldMap m) = C := by
    calc
      D.image (foldMap m) = (E.image (foldMap m)).image (fun x => x+x) := by
        dsimp only [D]
        rw [image_image,image_image]
        congr 1
        funext x
        simp [f,map_sub,map_add,hc]
      _ = C := by rw [proj,cycle]
  have perm : D.image f = D := by
    apply Subset.antisymm (image_mono f de)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have inD : foldMap m x ∈ D.image (foldMap m) := by
      rw [dp, ← proj]
      exact mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := mem_image.mp inD
    exact mem_image.mpr ⟨y,hy,congrArg (· - c) ((foldMap_eq_iff _ _).mp he)⟩
  refine ⟨c,D,(foldMap_eq_zero_iff c).mp hc,de.trans EA,perm,dp,?_⟩
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [perm])
  intro x hx y hy he
  exact inj hx hy (congrArg (· - c) ((foldMap_eq_iff x y).mp he))

/-- If the split label belongs to the cycle, the stable affine lift
contains a spare opposite point. This rules out a separate involution. -/
theorem no_split_cycle [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {t : ZMod (2*m)} (ht : t ∈ A)
    (nonzero : foldMap m t ≠ 0) (order : foldMap m t + foldMap m t = 0)
    {C : Finset (ZMod m)} (outside : foldMap m t ∉ C)
    (mem : foldMap m a ∈ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  obtain ⟨c,D,hc,inside,stable,proj,inj⟩ := lift_partial_cycle hv ha hb mem cycle covered
  have mem' : foldMap m a ∈ D.image (foldMap m) := by rwa [proj]
  obtain ⟨y,hy,he⟩ := mem_image.mp mem'
  have alt : y+m ∈ A := by
    rcases foldMap_kernel (y-a) (by rw [map_sub,he,sub_self]) with e | e
    · rwa [sub_eq_zero.mp e]
    · rw [sub_eq_iff_eq_add.mp e, add_right_comm, half_add_half, zero_add]
      exact ha
  have ye : foldMap m (y+m) = foldMap m a := by rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he]
  have yout : y+m ∉ D := by
    intro yin
    have h : y+m = y := inj yin hy (ye.trans he.symm)
    exact half_ne_zero (m := m) (add_left_cancel (h.trans (add_zero _).symm))
  have tout : t ∉ D := fun h => outside (proj ▸ mem_image_of_mem (foldMap m) h)
  have diff : t ≠ y+m := fun h => outside (by rwa [h,ye])
  have card : C.card = D.card := by rw [← proj, card_image_of_injOn inj]
  exact affine_cycle_obstruction hv inside (by omega) stable hc hy alt yout ht tout diff
    (lift_nonzero_involution nonzero order)

/-- General terminality. The only hypotheses on the projected cycle
are closure under doubling as a permutation and cardinality at least
three. Neither the binary modulus nor an upper bound is needed. -/
theorem cycle_involution_terminal [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A) (hn : ¬ DoubleInj A)
    {t : ZMod m} (nonzero : t ≠ 0) (order : t+t = 0)
    {C : Finset (ZMod m)} (outside : t ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (proj : A.image (foldMap m) = insert t C) : False := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber hn
  have covered : C ⊆ A.image (foldMap m) := by rw [proj]; exact subset_insert _ _
  have inBase : foldMap m a ∈ insert t C := proj ▸ mem_image_of_mem _ ha
  rcases mem_insert.mp inBase with e | e
  · subst t
    exact no_split_involution hv ha hb nonzero order outside size cycle covered
  · have tin : t ∈ A.image (foldMap m) := by rw [proj]; exact mem_insert_self _ _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp tin
    exact no_split_cycle hv ha hb hu nonzero order outside e size cycle covered
end Research.Modulus

#print axioms Research.Modulus.no_split_involution
#print axioms Research.Modulus.affine_cycle_obstruction
#print axioms Research.Modulus.lift_partial_cycle
#print axioms Research.Modulus.cycle_involution_terminal
