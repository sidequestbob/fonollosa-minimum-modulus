import FormalReduction.Generators

/-!
The four-successive-label theorem, including affine translation.
There is no classification assumption in this file.
-/

namespace Research.Modulus
open Finset

variable {N : ℕ} [NeZero N] {A C : Finset (ZMod N)} {g c : ZMod N}

/-- The two injective basic forms follow from any stable subset
of size at least four. -/
theorem Orbit.Stable.basic (h : Orbit.Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < C.card)
  have closed := h.closure large short inj
  rcases h.shape (by omega) inj closed with equal | ⟨t,out,nz,order,eq,odd⟩
  · subst C
    exact Or.inl (h.binary inj hx short)
  · exact Or.inr (h.even (by omega) inj hx short out nz order eq odd)

/-- Four distinct successive labels at the zero center. -/
theorem four_path_basic_zero (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨C,sub,large,cycle⟩ := four_path_cycle short hv inj path nd
  exact Orbit.Stable.basic ⟨hv,sub,cycle⟩ large short inj

/-- Four distinct successive labels at any affine doubling center.
The board size follows only from the displayed labels. -/
theorem four_path_classification (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x+c ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  let B := A.image (fun x => 1*x+(-c))
  have aff : AffineEquivalent A B := ⟨1,-c,isUnit_one,rfl⟩
  have inside (x) (hx : x ∈ [g,2*g,4*g,8*g]) : x ∈ B :=
    mem_image.mpr ⟨x+c,path x hx,by simp⟩
  have small : N < 2^B.card := by rwa [← aff.card_eq]
  have result := four_path_basic_zero small (aff.valid hv) (aff.doubleInj inj) inside nd
  unfold EvenException at result ⊢
  rw [← aff.card_eq] at result
  rcases result with ⟨mod,pow⟩ | ⟨even,h,eq,mersenne,cyc⟩
  · exact Or.inl ⟨mod,aff.trans pow⟩
  · exact Or.inr ⟨even,h,eq,mersenne,aff.trans cyc⟩

/-- Interface at the size used in the injective classification. -/
theorem four_path_basic (_size : 6 ≤ A.card)
    (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    {c g : ZMod N} (path : ∀ x ∈ [g,2*g,4*g,8*g], x+c ∈ A)
    (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A :=
  four_path_classification short hv inj path nd

end Research.Modulus

#print axioms Research.Modulus.Orbit.Stable.basic
#print axioms Research.Modulus.four_path_classification
#print axioms Research.Modulus.four_path_basic
