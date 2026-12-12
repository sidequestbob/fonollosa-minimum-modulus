import FormalCenters.Measures
import FormalRows.Support
import FormalRows.Small

/-! Families indexed by actual gap and adjusted anchor cost. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

abbrev Tags := ℕ → ℕ → Prop
variable {tags : Tags} {i : Inventory M} {m k : ℕ} {T : Finset (ZMod M)}

def family (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) : Finset (Inventory M) :=
  ((exterior A g).powerset ×ˢ (exterior A g).powerset).filter fun i =>
    Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2

lemma mem_family :
    i ∈ family A g tags ↔ Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨_,m,k,_,r⟩ := h
  exact mem_product.mpr ⟨mem_powerset.mpr r.src,mem_powerset.mpr r.dst⟩

lemma Rule.member (r : Rule A g m k S T) (type : tags m k) :
    (S\T,T\S) ∈ family A g tags := by
  refine mem_family.mpr ⟨?_,m,k,type,r.reduce⟩
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1

lemma family_rows (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows (exterior A g) (family A g tags) Prod.fst Prod.snd where
  pos i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.src
  neg i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.dst
  disj _ hi := (mem_family.mp hi).1
  inj _ _ _ _ p q := Prod.ext p q

lemma rows_A (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows A (family A g tags) Prod.fst Prod.snd where
  pos _ hi := ((family_rows A g tags).pos _ hi).trans (ext_sub A g)
  neg _ hi := ((family_rows A g tags).neg _ hi).trans (ext_sub A g)
  disj := (family_rows A g tags).disj
  inj _ _ _ _ p q := Prod.ext p q

lemma family_cross (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1) :
    Crossing (family A g tags) Prod.fst Prod.snd := by
  intro i hi j hj ne
  obtain ⟨di,m,k,ti,r⟩ := mem_family.mp hi
  obtain ⟨dj,n,l,tj,t⟩ := mem_family.mp hj
  obtain ⟨up,dn⟩ := close m k n l ti tj
  exact r.cross h hv t di dj up dn (fun a b => ne (Prod.ext a b))

lemma family_strip [NeZero M] (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1)
    (forced : ∀ i ∈ family A g tags, K ⊆ i.1 ∧ 1 ≤ (i.1\K).card + i.2.card) :
    measure (family A g tags) (unitWt M) ≤ mass K.card 0 * (1/2) := by
  have hc := family_cross h hv close
  have hd := (family_rows A g tags).disj
  have hx (i : Inventory M) (hi : i ∈ family A g tags) := (forced i hi).1
  have hy (i : Inventory M) (_ : i ∈ family A g tags) := empty_subset i.2
  rw [measure_unit,sum_mass_strip (U:=Prod.fst) (V:=Prod.snd) hx hy,card_empty]
  apply mul_le_mul_of_nonneg_left _ (mass_pos _ _).le
  simp only [sdiff_empty]
  exact (hc.pin_pos hd hx).support_one
    (fun i hi => (hd i hi).mono_left sdiff_subset) (fun i hi => (forced i hi).2)

def band (m k : ℕ) : Tags := fun a b => a = m ∧ b = k

lemma mem_band :
    i ∈ family A g (band m k) ↔ Disjoint i.1 i.2 ∧ Rule A g m k i.1 i.2 := by
  rw [mem_family]
  unfold band
  simp

end
end FormalCenters
