import FormalCenters.Shortfall

/-! A repeated rival by one or two carries excludes both low cases at gap three. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {z : ZMod M}

lemma carried (hy : y ∈ P) : (P.erase y).val.sum + y = P.val.sum := by
  rw [val_sum_id,val_sum_id]
  exact sum_erase_add _ _ hy

lemma no_equal_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 3 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (y2 : 2*y ∈ A) : False := by
  have yA := ext_sub A g (r.src hy)
  have old := ((Supported.of_sub (r.dst.trans (ext_sub A g))).cons yA).cons h.one
  have new := (Supported.of_sub ((erase_subset y P).trans (r.src.trans (ext_sub A g)))).cons y2
  have yn : y ∉ Q := disjoint_left.mp dj hy
  have gn : g ∉ Q := fun gh => anchor_not_ext A g (r.dst gh)
  have gy : g ≠ y := fun e => anchor_not_ext A g (r.src (e.symm ▸ hy))
  refine impossible_twice hv h.two old ?_ new ?_ ?_
  · simp [gy,gn,yn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy

lemma no_negative_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 4 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (hz : z ∈ P) (h2 : 2*y ∈ P) (z2 : 2*z ∈ A)
    (sep : [y,z,2*y].Nodup) : False := by
  have yA := ext_sub A g (r.src hy)
  have zA := ext_sub A g (r.src hz)
  have y2 := ext_sub A g (r.src h2)
  have old := (((Supported.of_sub (r.dst.trans (ext_sub A g))).cons y2).cons zA).cons yA
  have sub := (erase_subset z (P.erase y)).trans ((erase_subset y P).trans (r.src.trans (ext_sub A g)))
  have new := ((Supported.of_sub sub).cons h.two).cons z2
  have yn := disjoint_left.mp dj hy
  have zn := disjoint_left.mp dj hz
  have tn := disjoint_left.mp dj h2
  simp only [List.nodup_cons,List.mem_cons,not_or] at sep
  have hz' := mem_erase.mpr ⟨Ne.symm sep.1.1,hz⟩
  refine impossible_twice hv y2 old ?_ new ?_ ?_
  · simp [sep.1.1,sep.1.2.1,sep.2.1.1,yn,zn,tn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    have := card_erase_add_one hz'
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy - carried hz'

def mids (y z : ZMod M) : Finset (ZMod M) := {y,z}
def tips (y z : ZMod M) : Finset (ZMod M) := {2*y,2*z}
def otherFour (y z : ZMod M) := mids y z ∪ tips y z

structure Branches (A : Finset (ZMod M)) (g y z : ZMod M) : Prop where
  separated : Disjoint (mids y z) (tips y z)
  mid_ext : mids y z ⊆ exterior A g
  tip_ext : tips y z ⊆ exterior A g
  low : mids y z ⊆ outputs A 0
  high : ∀ x ∈ tips y z, Capacity A 0 {x} 3
  step_in : ∀ x ∈ mids y z, 2*x ∈ A
  mid_card : (mids y z).card = 2
  tip_card : (tips y z).card = 2
  distinct : [y,z,2*y].Nodup

lemma Three.branches (t : Three A g y z) : Branches A g y z := by
  have yA := outputs_sub A 0 t.from_y
  have zA := outputs_sub A 0 t.from_z
  have m := t.separate
  simp only [List.nodup_cons,List.mem_cons,not_or] at m
  obtain ⟨⟨_,gy,gy',gz,gz',_⟩,⟨dy,dy',dz,dz',_⟩,⟨yy',yz,yz',_⟩,⟨uy,uv,_⟩,⟨zz',_⟩,_⟩ := m
  refine ⟨by simp [mids,tips,Ne.symm yy',Ne.symm yz',uy,Ne.symm zz'],?_,?_,?_,?_,?_,
    by simp [mids,yz],by simp [tips,uv],by simp [yz,yy',Ne.symm uy]⟩
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy,Ne.symm gy,yA⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz,Ne.symm gz,zA⟩))
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy',Ne.symm gy',t.to_y⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz',Ne.symm gz',t.to_z⟩))
  · exact insert_subset t.from_y (singleton_subset_iff.mpr t.from_z)
  · intro x hx
    simp only [tips,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using ((cap_output t.from_y).add (cap_output t.from_y)).before yA
        (by simpa using t.to_y)
    · simpa using ((cap_output t.from_z).add (cap_output t.from_z)).before zA
        (by simpa using t.to_z)
  · intro x hx
    simp only [mids,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact t.to_y
    · exact t.to_z

lemma Branches.four (b : Branches A g y z) : (otherFour y z).card = 4 := by
  rw [otherFour,card_union_of_disjoint b.separated,b.mid_card,b.tip_card]

end
end FormalCenters
