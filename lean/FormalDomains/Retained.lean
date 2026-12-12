import FormalDomains.Domains

/-!
Length reduction by (s,2), with s the sum of the two centers.
Retained representatives need payment only up to the middle
length. We need not pick their realizations in advance.
-/

namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {s x y z : ZMod M} {l m n e : ℕ}

def tag (s x : ZMod M) (l : ℕ) : Grid M := (x-(l/2) • s,l)

def need (n l : ℕ) := (n/2 + 1 - l)/2

def Spend (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop :=
  ∀ q ≤ need A.card l, ∃ w, Supported A w ∧ w.sum = x + q • s ∧
    w.card = l + 2*q ∧ (0 < e + q → ¬ w.Nodup)

structure Retained (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop where
  small : e ≤ 1
  first : Spend A s x l e
  partner : ∃ y m, x + y = A.val.sum + e • s ∧ l + m = A.card + 2*e ∧ Spend A s y m e

theorem Spend.initial (a : Spend A s x l e) :
    ∃ w, Supported A w ∧ w.sum = x ∧ w.card = l ∧ (0 < e → ¬w.Nodup) := by
  simpa using a 0 (Nat.zero_le _)

theorem matched (a : Spend A s x l e) (b : Spend A s y m e)
    (sum : x+y = A.val.sum + e • s) (len : l+m = A.card + 2*e) (small : e ≤ 1) :
    Retained A s x l e ∧ Retained A s y m e :=
  ⟨⟨small,a,y,m,sum,len,b⟩,⟨small,b,x,l,(add_comm _ _).trans sum,(add_comm _ _).trans len,a⟩⟩

theorem tag_diff (h : tag s x l = tag s z n) (less : n < l) :
    ∃ q > 0, l = n + 2*q ∧ x = z + q • s := by
  have par := (ZMod.natCast_eq_natCast_iff' l n 2).mp (congrArg Prod.snd h)
  let q := l/2-n/2
  have eq : l/2 = n/2 + q := by unfold q; omega
  have e : x - (l/2) • s = z - (n/2) • s := congrArg Prod.fst h
  rw [eq,add_smul] at e
  exact ⟨q,by omega,by omega,by linear_combination e⟩

/-- After accounting for any prepayment, the two available
capacities add up to the deficit, including when n is odd. -/
theorem enough {q N : ℕ} (tot : n+2*q+m = N+2*e) (qpos : 0 < q) (small : e ≤ 1) :
    ∃ i ≤ need N n, ∃ j ≤ need N m, i+j+e = q := by
  refine ⟨min (q-e) (need N n),min_le_right _ _,q-e-min (q-e) (need N n),?_,?_⟩ <;>
    unfold need <;> omega

theorem Retained.shorter (a : Retained A s x l e) (valid : Valid A)
    {f : ℕ} (b : Spend A s z n f) (eq : tag s x l = tag s z n) : l ≤ n := by
  by_contra! less
  obtain ⟨q,hq,len,sum⟩ := tag_diff eq less
  obtain ⟨y,m,sy,ly,by'⟩ := a.partner
  rw [len] at ly
  obtain ⟨i,hi,j,hj,cost⟩ := enough ly hq a.small
  obtain ⟨u,hu,su,cu,du⟩ := b i hi
  obtain ⟨w,hw,sw,cw,dw⟩ := by' j hj
  have count : (u+w).card = A.val.card := by
    rw [Multiset.card_add,cu,cw,card_val]; omega
  have ev : (u+w).sum = A.val.sum := by
    rw [Multiset.sum_add,su,sw]
    rw [sum,← cost,add_smul,add_smul] at sy
    linear_combination sy
  have word := subword_eq_of_valid valid le_rfl (hu.add hw) count ev
  have nd := A.nodup
  rw [← word,Multiset.nodup_add] at nd
  by_cases positive : 0 < i
  · exact du (by omega) nd.1
  · exact dw (by omega) nd.2.1

theorem Retained.unique {f : ℕ} (a : Retained A s x l e) (b : Retained A s z n f)
    (valid : Valid A) (eq : tag s x l = tag s z n) : l = n ∧ x = z := by
  have len := le_antisymm (a.shorter valid b.first eq) (b.shorter valid a.first eq.symm)
  subst n
  exact ⟨rfl,sub_left_inj.mp (congrArg Prod.fst eq : x - (l/2) • s = z - (l/2) • s)⟩

end
end FormalDomains.Joint
