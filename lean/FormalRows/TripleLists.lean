import FormalRows.Lists

/-! Verified covers for three distinguished rank-two rows. -/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}

set_option maxHeartbeats 1500000 in
theorem cover_cead_acbe {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,c} {b,e}) :
    Cover s P Q {a,b,c,d,e}
      {{b,d},{d,e},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_adbe {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,d} {b,e}) :
    Cover s P Q {a,b,c,d,e}
      {{b,d},{d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_bdae {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {b,d} {a,e}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{a,d},{d,e},{a,c,d},{a,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_cdbe {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {c,d} {b,e}) :
    Cover s P Q {a,b,c,d,e}
      {{b,d},{d,e},{a,d,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_debc {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,e} {b,c}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{b,d},{c,d},{a,c,d},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_dfac {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,c}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{c,d},{a,c,d},{a,c,f},{a,d,e},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_dfae {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,e}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{d,e},{a,c,d},{a,c,f},{a,d,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_dfbc {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,c}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{b,d},{c,d},{a,c,d},{a,c,f},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead_dfbe {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,e}) :
    Cover s P Q {a,b,c,d,e,f}
      {{b,d},{d,e},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_ceaf_dfbe {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f})
    (r2 : Meets s P Q {d,f} {b,e}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,d,e},{b,c,f}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

end
end Research.Modulus.SignedRows
