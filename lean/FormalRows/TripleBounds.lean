import FormalRows.TripleLists

/-! The remaining mass after three distinguished rank-two rows. -/
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_acbe [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,c} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,d} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead_acbe letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={b,d}) (U:={b,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bc,bd,cd]⟩
  have p1 := h.adjacent (T:={d,e}) (U:={a,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ad,ae,de]⟩
  have s0 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_adbe [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,d} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,d} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead_adbe letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have s0 := h.half (C:={a,b,c,d,e}) (T:={b,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d,e}) (T:={b,c,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_bdae [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {b,d} {a,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {a,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,c,d} +
        localMass s P Q {a,b,c,d,e} {a,d,e} := by
    apply le_trans ((cover_cead_bdae letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={a,c}) (U:={a,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ac,ad,cd]⟩
  have p1 := h.adjacent (T:={a,d}) (U:={a,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ad,ae,de]⟩
  have s0 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_cdbe [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {c,d} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead_cdbe letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have s0 := h.half (C:={a,b,c,d,e}) (T:={b,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d,e}) (T:={a,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_debc [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,e} {b,c}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {c,d} +
        localMass s P Q {a,b,c,d,e} {a,c,d} +
        localMass s P Q {a,b,c,d,e} {b,c,d} := by
    apply le_trans ((cover_cead_debc letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={a,c}) (U:={a,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ac,ad,cd]⟩
  have p1 := h.adjacent (T:={b,d}) (U:={b,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bc,bd,cd]⟩
  have s0 := h.half (C:={a,b,c,d,e}) (T:={c,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_dfac [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,c}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{a,d},{c,d},{a,c,d},{a,c,f},{a,d,e},{b,c,d}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfac letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [ad] at three
    · simp [cd] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{c,d},by simp [V],card_pair cd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 7 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 7 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_dfae [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,e}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{a,d},{d,e},{a,c,d},{a,c,f},{a,d,e},{b,d,e}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfae letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [ad] at three
    · simp [de] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{d,e},by simp [V],card_pair de,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 7 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 7 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_dfbc [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,c}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{b,d},{c,d},{a,c,d},{a,c,f},{b,c,d},{b,d,e}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfbc letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [bd] at three
    · simp [cd] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 7 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 7 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_cead_dfbe [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,e}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{b,d},{d,e},{a,d,e},{b,c,d},{b,d,e}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfbe letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · simp [bd] at three
    · simp [de] at three
    · exact ⟨{d,e},by simp [V],card_pair de,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 5 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 5 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith

set_option maxHeartbeats 1500000 in
theorem High.cap_ceaf_dfbe [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f})
    (r2 : Meets s P Q {d,f} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e,f} {a,d,e} +
        localMass s P Q {a,b,c,d,e,f} {b,c,f} := by
    apply le_trans ((cover_ceaf_dfbe letters r0 r1 r2).sum h.disj)
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have s0 : localMass s P Q {a,b,c,d,e,f} {a,d,e} ≤ 1 :=
    (h.cross.chosen _ _).le_default (h.rows _ _).disj
  have s1 : localMass s P Q {a,b,c,d,e,f} {b,c,f} ≤ 1 :=
    (h.cross.chosen _ _).le_default (h.rows _ _).disj
  rw [size] at bound
  linarith

end
end Research.Modulus.SignedRows
