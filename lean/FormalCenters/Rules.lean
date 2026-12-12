import FormalCenters.Anchors
import FormalReduction.Payment

/-! Two fixed labels constrain the actual step and both coefficients of every exterior rule. -/
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T P' Q' : Finset (ZMod M)} {m k n l : ℕ}

lemma Anchor.pay (h : Anchor A g) (hv : Valid A)
    {U V : Multiset (ZMod M)}
    (old : Supported (exterior A g) U) (new : Supported (exterior A g) V)
    (sq : U.Nodup) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (len : (U.card : ℤ) - V.card = a + b - 2)
    (sum : U.sum - V.sum = (2*a + b - 3) • g) :
    a = 1 ∧ b = 1 ∧ V = U := by
  let C : Multiset (ZMod M) := ↑[g,2*g]
  let D := Multiset.replicate a.toNat (2*g) + Multiset.replicate b.toNat g
  have inside (x : ZMod M) (hx : x ∈ C) : x ∈ A := by
    simp [C] at hx
    rcases hx with rfl | rfl
    · exact h.one
    · exact h.two
  have outside (x : ZMod M) (hx : x ∈ C) : x ∉ exterior A g := by
    simp [C] at hx
    rcases hx with rfl | rfl <;> simp
  have paid (x : ZMod M) (hx : x ∈ D) : x ∈ C := by
    rcases Multiset.mem_add.mp hx with hx|hx <;>
      rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len' : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (2*a+b) • g := by
    rw [← Int.toNat_of_nonneg ha,← Int.toNat_of_nonneg hb]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  have cs : C.sum = (3:ℤ) • g := by simp [C,zsmul_eq_mul]; ring
  have sum' : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨eq,same⟩ := exterior_word_unique hv (ext_sub A g) inside outside paid old new
    (by simp [C,h.ne.symm]) sq len' sum'
  have ea := congrArg (Multiset.count (2*g)) eq
  have eb := congrArg (Multiset.count g) eq
  simp [C,D,Multiset.count_replicate,h.ne,h.ne.symm] at ea eb
  exact ⟨by omega,by omega,same⟩

structure Rule (A : Finset (ZMod M)) (g : ZMod M) (m k : ℕ)
    (P Q : Finset (ZMod M)) : Prop where
  src : P ⊆ exterior A g
  dst : Q ⊆ exterior A g
  size : m + P.card = k + Q.card
  diff : Q.val.sum - P.val.sum = (2*(m:ℤ) - k) • g

lemma rule_of_gap [NeZero M] (h : Anchor A g) (hv : Valid A)
    (src : S ⊆ exterior A g) (dst : T ⊆ exterior A g)
    (pos : 0 < m) (gap : extMark g T = extMark g S + m • g) :
    2 ≤ m ∧ ∃ k, 2 ≤ k ∧ Rule A g m k S T := by
  have eq := extMark_step gap
  have lower : (T.card : ℤ) - S.card + 2 ≤ m := by
    by_contra! hle
    have e := h.pay hv (Supported.of_sub dst) (Supported.of_sub src) T.nodup
      (a := 1 + (m:ℤ)) (b := 1 + (T.card : ℤ) - S.card - m) (by omega) (by omega)
      (by change (T.card:ℤ) - S.card = _; omega) (by convert eq using 2; omega)
    omega
  have two : 2 ≤ m := by
    by_contra! hm
    have e := h.pay hv (Supported.of_sub src) (Supported.of_sub dst) S.nodup
      (a := 0) (b := 2 + (S.card : ℤ) - T.card) le_rfl (by omega)
      (by change (S.card:ℤ) - T.card = _; omega) (by
        rw [show (2*0 + (2 + (S.card:ℤ) - T.card) - 3) =
          -((m:ℤ) + T.card - S.card) by omega,neg_smul,← eq,neg_sub])
    omega
  refine ⟨two,m + S.card - T.card,by omega,src,dst,by omega,?_⟩
  convert eq using 2
  omega

lemma sum_reduce (S T : Finset (ZMod M)) :
    (T\S).val.sum - (S\T).val.sum = T.val.sum - S.val.sum := by
  have p := sum_sdiff (show T ∩ S ⊆ T from inter_subset_left) (f:=id)
  have q := sum_sdiff (show S ∩ T ⊆ S from inter_subset_left) (f:=id)
  simp only [sdiff_inter_self_left, id_eq] at p q
  rw [inter_comm] at q
  rw [val_sum_id,val_sum_id,val_sum_id,val_sum_id]
  linear_combination p - q

lemma Rule.reduce (h : Rule A g m k S T) : Rule A g m k (S\T) (T\S) where
  src := sdiff_subset.trans h.src
  dst := sdiff_subset.trans h.dst
  size := by
    have p := card_sdiff_add_card_inter S T
    have q := card_sdiff_add_card_inter T S
    rw [inter_comm] at q
    have := h.size
    omega
  diff := (sum_reduce S T).trans h.diff

lemma Rule.displacement (h : Rule A g m k P Q) :
    disp P Q = -((2*(m:ℤ) - k) • g) := by
  rw [← h.diff,neg_sub]; rfl

lemma Rule.force (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1) (dj : Disjoint P Q') :
    m = n ∧ k = l ∧ Q.val + P'.val = P.val + Q'.val := by
  have sq : (P.val + Q'.val).Nodup := (P.disjUnion Q' dj).nodup
  have o := (Supported.of_sub r.src).add (Supported.of_sub t.dst)
  have f := (Supported.of_sub r.dst).add (Supported.of_sub t.src)
  have s := r.size
  have s' := t.size
  obtain ⟨eq,eq',word⟩ := h.pay hv o f sq
    (a:=1 + (n:ℤ) - m) (b:=1 + (k:ℤ) - l) (by omega) (by omega)
    (by rw [Multiset.card_add,Multiset.card_add]; simp only [← Finset.card_def]; omega)
    (by
      rw [Multiset.sum_add,Multiset.sum_add,
        show 2 * (1 + (n:ℤ) - m) + (1 + (k:ℤ) - l) - 3 =
          (2 * (n:ℤ) - l) - (2 * (m:ℤ) - k) by ring,sub_smul,← r.diff,← t.diff]
      abel)
  exact ⟨by omega,by omega,word⟩

lemma Rule.cross (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (dr : Disjoint P Q) (dt : Disjoint P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1)
    (distinct : P = P' → Q = Q' → False) : ∃ x ∈ P, x ∈ Q' := by
  by_contra f
  obtain ⟨rfl,rfl,_⟩ := r.force h hv t up dn (not_not.mp (mt not_disjoint_iff.mp f))
  have s := r.size
  have s' := t.size
  exact f (cross_of_disp hv (r.src.trans (ext_sub A g)) (r.dst.trans (ext_sub A g))
    (t.src.trans (ext_sub A g)) (t.dst.trans (ext_sub A g)) dr dt (by omega)
    (r.displacement.trans t.displacement.symm) distinct)

end
end FormalCenters
