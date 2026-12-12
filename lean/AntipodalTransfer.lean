import ExchangePacking

namespace Research.Modulus

/-- In a valid board a squarefree triple cannot be replaced by a repeated pair
and one other board label. -/
theorem triple_ne_repeated {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a b z x y : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    a+b+z ≠ x+x+y := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,z}
  let w : Multiset (ZMod N) := {x,x,y}
  have nd : v.Nodup := by simp [v, hab, haz, hbz]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro p hp
    simp [v] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have mem : ∀ p ∈ w, p ∈ A := by
    intro p hp
    simp [w] at hp
    rcases hp with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub mem (by simp [v,w])
    (by simpa [v,w,add_assoc] using eq.symm)
  have bad : w.Nodup := same ▸ nd
  simp [w] at bad

/-- A lifted quotient edge is forced in the presence of the pair a,a+h.
Here h is the involution, y is the chosen image of the split point, and z
is the predicted image of x. The premise says its quotient class is occupied. -/
theorem antipodal_edge_transfer {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a h x y z : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (ha : a ∈ A) (hb : a+h ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (edge : z=x+x-(a+a-y)) (occupied : z ∈ A ∨ z+h ∈ A) : z ∈ A := by
  rcases occupied with good | wrong
  · exact good
  by_contra absent
  have hab : a ≠ a+h := by intro e; exact hh (by simpa using e.symm)
  have invol : z+h+h=z := by rw [add_assoc,order,add_zero]
  have haz : a ≠ z+h := by
    intro e
    apply absent
    rwa [e,invol] at hb
  have hbz : a+h ≠ z+h := by
    intro e
    exact absent (add_right_cancel e ▸ ha)
  apply triple_ne_repeated hv ha hb wrong hx hy hab haz hbz
  calc
    a+(a+h)+(z+h) = (a+a+z)+(h+h) := by abel
    _ = x+x+y := by rw [order,add_zero,edge]; abel

/-- Every closed affine doubling map on a quotient with two-point fibers
lifts to a closed affine doubling map on a valid board containing a full fiber. -/
theorem affine_doubling_lifts {N : ℕ} {Q : Type*} [AddCommGroup Q]
    (π : ZMod N →+ Q) {A : Finset (ZMod N)} (hv : Valid A)
    {a h : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (kernel : ∀ t, π t=0 → t=0 ∨ t=h) (ha : a ∈ A) (hb : a+h ∈ A)
    {C : Q} (closed : ∀ x ∈ A, ∃ w ∈ A, π w=π x+π x-C) :
    ∃ c : ZMod N, π c=C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨y,hy,ey⟩ := closed a ha
  let c := a+a-y
  have ec : π c=C := by simp [c,map_sub,map_add,ey]
  refine ⟨c,ec,?_⟩
  intro x hx
  obtain ⟨w,hw,ew⟩ := closed x hx
  let z := x+x-c
  have ez : π z=π w := by simp [z,map_sub,map_add,ec,ew]
  have ek : π (w-z)=0 := by rw [map_sub,ez,sub_self]
  apply antipodal_edge_transfer hv hh order ha hb hx hy (z:=z) rfl
  rcases kernel (w-z) ek with e | e
  · exact Or.inl (sub_eq_zero.mp e ▸ hw)
  · have eq : w=z+h := by rw [add_comm]; exact (sub_eq_iff_eq_add).mp e
    exact Or.inr (eq ▸ hw)

end Research.Modulus
