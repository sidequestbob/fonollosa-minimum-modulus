import FormalRows.Sites

/-! Verified covers for one or two distinguished rank-two rows. -/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}

set_option maxHeartbeats 1500000 in
theorem cover_one {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d}) :
    Cover s P Q {a,b,c,d}
      {{c},{d},{a,c},{a,d},{b,c},{b,d},{c,d},{a,c,d},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cdab {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,b}) :
    Cover s P Q {a,b,c,d}
      {{a,c},{a,d},{b,c},{b,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 t1 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d}) :
    Cover s P Q {a,b,c,d,e}
      {{d},{a,c},{a,d},{b,d},{c,d},{d,e},{a,c,d},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cdae {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,e}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{a,d},{c,e},{d,e},{a,c,e},{a,d,e},{b,c,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_ceaf {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{c,f},{d,f},{a,c,d},{a,c,f},{a,d,e},{a,d,f},{b,c,f},{b,d,f},{c,d,f},{d,e,f},{a,c,d,f},{a,d,e,f},{b,c,d,f},{b,d,e,f}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

end
end Research.Modulus.SignedRows
