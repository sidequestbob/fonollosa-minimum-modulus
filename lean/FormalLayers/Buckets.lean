import FormalLayers.Indices
import FormalLayers.Ordered
import FormalLayers.FirstMoments
import FormalLayers.Growth

/-! The retained (x,y) indices. Excluding the no-pivot bucket loses no
moment, upper vacancy bound, or positive tail count. -/
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {n s x y k : ℕ}

def xySet (n s : ℕ) :=
  (range (n-s+2) ×ˢ range (n+1)).filter fun p =>
    0 < p.1 + p.2 ∧ p.1+p.2 ≤ n ∧ (s = 2 → p.1 = 1 ∧ p.2 = 0)

lemma xySet_iff : (x,y) ∈ xySet n s ↔ x ≤ n-s+1 ∧ 0 < x+y ∧ x+y ≤ n ∧
    (s=2 → x=1 ∧ y=0) := by
  simp only [xySet,mem_filter,mem_product,mem_range]
  omega

def minUsed (s x y : ℕ) := x+(s-2)+(if 2 ≤ x+y then 1 else 0)

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {z : G}

def xy (A : Finset G) (s : ℕ) (z : G) := ((plain A s z).card,(triple A s z).card)

lemma xy_mem (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    xy A s z ∈ xySet A.card s ↔ (labels A s z).Nonempty := by
  rw [xy,xySet_iff,← card_pos,labels_card hv]
  refine ⟨fun h => h.2.1,fun h => ⟨bound_plain hv hd hs hs' z,h,labels_bound hv s z,?_⟩⟩
  rintro rfl
  exact small_pivots hd z (card_pos.mp (by rwa [labels_card hv]))

lemma xy_zero (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (h : xy A s z ∉ xySet A.card s) : xy A s z = (0,0) := by
  rw [xy_mem hv hd hs hs',← card_pos,labels_card hv] at h
  exact Prod.ext (show (plain A s z).card = 0 by omega) (show (triple A s z).card = 0 by omega)

variable [Fintype G]

def tailCount (A : Finset G) (s a b : ℕ) :=
  ((repeated A s).filter fun z => a ≤ (plain A s z).card ∧ b ≤ (triple A s z).card).card

def bucketSum (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ p ∈ xySet A.card s, f p.1 p.2 * (bucket A s p.1 p.2).card

lemma bucket_eq (A : Finset G) (s : ℕ) (p : ℕ × ℕ) :
    bucket A s p.1 p.2 = (repeated A s).filter fun z => xy A s z = p := by
  rcases p with ⟨x,y⟩
  simp only [bucket,xy,Prod.mk.injEq]

lemma bucket_reindex (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    bucketSum A s f =
      ∑ z ∈ repeated A s with xy A s z ∈ xySet A.card s, f (xy A s z).1 (xy A s z).2 := by
  unfold bucketSum
  rw [← sum_fiberwise_eq_sum_filter' _ _ (xy A s) (fun p => f p.1 p.2)]
  exact sum_congr rfl fun p _ => by rw [bucket_eq,sum_const,smul_eq_mul,mul_comm]

lemma bucket_total (A : Finset G) (s : ℕ) :
    bucketSum A s (fun _ _ => 1) ≤ (repeated A s).card := by
  rw [bucket_reindex,sum_const,smul_eq_mul,mul_one]
  exact card_filter_le ..

lemma bucket_moment (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0) :
    bucketSum A s f = ∑ z ∈ repeated A s, f (plain A s z).card (triple A s z).card := by
  rw [bucket_reindex]
  refine sum_subset (filter_subset ..) fun z h h' => ?_
  have eq := xy_zero hv hd hs hs' (fun k => h' (mem_filter.mpr ⟨h,k⟩))
  rw [eq]
  exact hz

lemma bucket_tail (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) {a b : ℕ} (h : 0 < a+b) :
    bucketSum A s (fun x y => if a ≤ x ∧ b ≤ y then 1 else 0) = tailCount A s a b := by
  rw [bucket_moment hv hd hs hs' _ (by split <;> omega),tailCount,card_filter]

lemma vacancy_bucket (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hx : 1 ≤ x) :
    vacancyNum A s x +
      bucketSum A s (fun i j => if i=x then minUsed s i j else 0) ≤
      bucketSum A s (fun i _ => if i=x then A.card else 0) := by
  rw [bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),
      bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),vacancyNum,sum_filter,
      ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases he : (plain A s z).card = x
  · have hh := many_used hv hd hs (z:=z) (card_pos.mp (by rw [labels_card hv]; omega))
    rw [labels_card hv] at hh
    have hu := used_unused A s z
    rw [if_pos he,if_pos he,if_pos he]
    unfold minUsed
    omega
  · simp [he]

lemma vacancy_weighted (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    (∑ x ∈ xSet A.card s, x * vacancyNum A s x) = unusedNum A (s-1) := by
  rw [unusedNum_eq hv,Nat.sub_add_cancel (by omega)]
  unfold vacancyNum
  simp only [mul_sum]
  calc
    _ = ∑ x ∈ xSet A.card s, ∑ z ∈ repeated A s with (plain A s z).card = x,
        (plain A s z).card * (unused A s z).card := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter _ _ (fun z => (plain A s z).card)]
      refine sum_subset (filter_subset ..) fun z hz h => ?_
      have hb := bound_plain hv hd hs hs' z
      have hzero : (plain A s z).card = 0 := by
        by_contra! hne
        exact h (mem_filter.mpr ⟨hz,xSet_iff.mpr ⟨by omega,hb⟩⟩)
      rw [hzero,zero_mul]

lemma vacancy_le (A : Finset G) (s x : ℕ) :
    vacancyNum A s x ≤ A.card * Fintype.card G := by
  calc
    _ ≤ ∑ _z ∈ (repeated A s).filter (fun z => (plain A s z).card = x), A.card :=
      sum_le_sum fun z _ => card_filter_le ..
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_univ _)

end
#print axioms bucket_moment
#print axioms vacancy_bucket
#print axioms vacancy_weighted
end FormalLayers
