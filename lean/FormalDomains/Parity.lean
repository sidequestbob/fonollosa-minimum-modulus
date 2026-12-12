import FormalDomains.Masks
import FormalCenters.Splits

/-!
Lengths modulo two. A pair of complementary repeated words of
combined length n+2 gives two exterior points. Both displayed lengths
are minimal, so they are determined by the points.
-/

namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

abbrev Grid (M : ℕ) := ZMod M × ZMod 2

variable {M : ℕ} {A S T : Finset (ZMod M)} {w : Multiset (ZMod M)}
  {x : Grid M} {m n : ℕ}

def sig (S : Finset (ZMod M)) : Grid M := (S.val.sum,S.card)
def unitTag (a : ZMod M) : Grid M := (a,1)
def point (a : ZMod M) (S : Finset (ZMod M)) : Grid M := sig S - unitTag a
def reflect (A : Finset (ZMod M)) (x : Grid M) : Grid M := sig A - x
def reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) := X.image (reflect A)
def cube (A : Finset (ZMod M)) := A.powerset.image sig

theorem sig_complement (sub : S ⊆ A) : sig (A \ S) = sig A - sig S := by
  apply eq_sub_iff_add_eq.mpr
  apply Prod.ext
  · simp only [Prod.fst_add,sig,sum_val]
    exact sum_sdiff sub
  · simp only [Prod.snd_add,sig,← Nat.cast_add,card_sdiff_add_card_eq_card sub]

theorem sig_insert {a : ZMod M} (h : a ∉ S) : sig (insert a S) = unitTag a + sig S := by
  simp [sig,unitTag,insert_val_of_notMem h,card_insert_of_notMem h,add_comm]

@[simp] theorem reflect_reflect (A : Finset (ZMod M)) (x : Grid M) :
    reflect A (reflect A x) = x := sub_sub_cancel .. 

theorem mem_reflSet {X : Finset (Grid M)} : x ∈ reflSet A X ↔ reflect A x ∈ X := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [reflect_reflect]
  · intro hx
    exact mem_image.mpr ⟨_,hx,reflect_reflect ..⟩

@[simp] theorem density_reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) :
    density A (reflSet A X) = density A X := by
  rw [density,density,reflSet,card_image_of_injective]
  exact Function.LeftInverse.injective (reflect_reflect A)

theorem padded (valid : Valid A) (zero : 0 ∈ A) (sub : S ⊆ A)
    (hw : Supported A w) (le : w.card ≤ S.card) (e : w.sum = S.val.sum) :
    w.Nodup ∧ S.card ≤ w.card + 1 := by
  let k := S.card - w.card
  have rep : Supported A (Multiset.replicate k 0) := by
    intro x hx
    rwa [Multiset.eq_of_mem_replicate hx]
  have eq := subword_eq_of_valid valid (val_le_iff.mpr sub) (hw.add rep)
    (by rw [Multiset.card_add,Multiset.card_replicate,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,e])
  have nd := S.nodup
  rw [← eq,Multiset.nodup_add] at nd
  refine ⟨nd.1,?_⟩
  have sk := nd.2.1
  have : k ≤ 1 := by
    match k with
    | 0 | 1 => omega
    | l+2 => simp [Multiset.replicate_succ] at sk
  unfold k at this
  omega

theorem sig_injective (valid : Valid A) (zero : 0 ∈ A)
    (hs : S ⊆ A) (ht : T ⊆ A) (e : sig S = sig T) : S = T := by
  have se : S.val.sum = T.val.sum := congrArg Prod.fst e
  have par := (ZMod.natCast_eq_natCast_iff' S.card T.card 2).mp (congrArg Prod.snd e)
  have length : S.card = T.card := by
    rcases le_total S.card T.card with le | le
    · have h := (padded valid zero ht (Supported.of_sub hs) le se).2
      rw [card_val] at h; omega
    · have h := (padded valid zero hs (Supported.of_sub ht) le se.symm).2
      rw [card_val] at h; omega
  exact same_subset (unique_of_valid valid) hs ht (Prod.ext se length)

theorem cube_card (valid : Valid A) (zero : 0 ∈ A) : (cube A).card = 2^A.card := by
  rw [cube,card_image_of_injOn,card_powerset]
  exact fun _ hs _ ht => sig_injective valid zero (mem_powerset.mp hs) (mem_powerset.mp ht)

section
variable [NeZero M]
def exterior (A : Finset (ZMod M)) := (univ : Finset (Grid M)) \ cube A

theorem exterior_small (valid : Valid A) (zero : 0 ∈ A) (short : M < 2^A.card) :
    density A (exterior A) < 1 := by
  have card : (exterior A).card < 2^A.card := by
    rw [exterior,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_prod,ZMod.card,ZMod.card,cube_card valid zero]
    omega
  rw [density,div_lt_one (by positivity)]
  exact_mod_cast card
end

def Repeated (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = x.1 ∧ w.card = m ∧ (m : ZMod 2) = x.2 ∧ ¬ w.Nodup

structure Frame (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop where
  at_point : Repeated A x m
  partner : ∃ k, m+k = A.card+2 ∧ Repeated A (reflect A x) k

namespace Frame

theorem other (h : Frame A x m) (e : m+n = A.card+2) :
    Frame A (reflect A x) n := by
  obtain ⟨k,ek,hk⟩ := h.partner
  have : k = n := by omega
  subst k
  exact ⟨hk,m,by omega,by rw [reflect_reflect]; exact h.at_point⟩

theorem shortest (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A)
    (hw : Supported A w) (e : w.sum = x.1) (p : (w.card : ZMod 2) = x.2) :
    m ≤ w.card := by
  obtain ⟨_,_,_,_,par,_⟩ := h.at_point
  obtain ⟨k,hk,v,hv,sv,cv,_,dup⟩ := h.partner
  have hp := (ZMod.natCast_eq_natCast_iff' w.card m 2).mp (p.trans par.symm)
  by_contra! less
  have l : (w+v).card ≤ A.card := by rw [Multiset.card_add]; omega
  have sum : (w+v).sum = A.val.sum := by
    rw [Multiset.sum_add,e,sv]
    change x.1 + (A.val.sum - x.1) = _
    abel
  have nd := (padded valid zero (Subset.refl _) (hw.add hv) l sum).1
  exact dup (Multiset.nodup_add.mp nd).2.1

theorem unique (h : Frame A x m) (g : Frame A x n) (valid : Valid A) (zero : 0 ∈ A) : m = n := by
  obtain ⟨w,hw,sw,rfl,pw,_⟩ := h.at_point
  obtain ⟨v,hv,sv,rfl,pv,_⟩ := g.at_point
  exact le_antisymm (h.shortest valid zero hv sv pv) (g.shortest valid zero hw sw pw)

theorem outside [NeZero M] (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A) :
    x ∈ exterior A := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  have sub := mem_powerset.mp hs
  have l := h.shortest valid zero (Supported.of_sub sub) rfl rfl
  obtain ⟨w,hw,sw,rfl,_,dup⟩ := h.at_point
  exact dup (padded valid zero sub hw l sw).1

end Frame
end
end FormalDomains
