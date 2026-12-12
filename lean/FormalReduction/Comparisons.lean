import FormalReduction.Payment
import FormalReduction.Deletion

/-!
Direct and shared-receiver tests for the four-label core. The joint
test is proved with actual multiset subtraction after a coordinatewise
nonnegativity check.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j : ZMod N}

structure Moves (A E : Finset (ZMod N)) (g : ZMod N)
    (f : Cube E → Cube E) (r : Cube E → Step) : Prop extends Core A E g where
  positive : ∀ S, 0 < (r S).1
  change : ∀ S, gain f S = (r S).2
  step : ∀ S, (f S).val.val.sum - S.val.val.sum = value (r S) • g

variable {f : Cube E → Cube E} {r : Cube E → Step} {R S T : Cube E}

theorem cube_inside (S : Cube E) : ∀ x ∈ S.val.val, x ∈ E :=
  fun _ hx => Deletion.subset S hx

def Feasible (a : Step) : Prop :=
  12 ≤ a.1 ∧ 7*a.2 < a.1 ∧ ¬ Test a 0 ∧ ¬ Test 0 a

instance (a : Step) : Decidable (Feasible a) := by unfold Feasible; infer_instance

/-- Direct comparison in both directions. -/
theorem Moves.feasible (m : Moves A E g f r) (S : Cube E) : Feasible (r S) := by
  have pos := m.positive S
  have fwd : ¬ Test (r S) 0 := by
    intro test
    have e := m.compare (cube_inside (f S)) (cube_inside S) (f S).val.nodup
      (by simpa [gain] using m.change S) (by simpa [value] using m.step S) test
    rw [e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  have rev : ¬ Test 0 (r S) := by
    intro test
    have e := m.compare (cube_inside S) (cube_inside (f S)) S.val.nodup
      (by have := m.change S; simp only [gain] at this; simp; omega)
      (by rw [show value 0 = 0 by rfl,zero_sub,neg_smul,←m.step S,neg_sub]) test
    rw [← e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  exact ⟨(slope pos fwd rev).1,(slope pos fwd rev).2,fwd,rev⟩

theorem Sends_source (h : Sends f R S i) :
    S.val.val = R.val.val + {i} := by rw [h.eq,add_comm,Multiset.singleton_add]

/-- Adjoining extra letters to put both sources over the same
word makes the displacements subtract exactly. Only the first
target is required to be squarefree. -/
theorem Moves.compare_moves (m : Moves A E g f r)
    {I J : Multiset (ZMod N)}
    (hi : ∀ x ∈ I, x ∈ E) (hj : ∀ x ∈ J, x ∈ E)
    (source : S.val.val + I = T.val.val + J)
    (sq : ((f S).val.val + I).Nodup) (test : Test (r S) (r T)) :
    (f T).val.val + J = (f S).val.val + I := by
  have inside {W : Cube E} {K : Multiset (ZMod N)} (h : ∀ x ∈ K, x ∈ E) :
      ∀ x ∈ W.val.val + K, x ∈ E := by
    intro x hx
    rcases Multiset.mem_add.mp hx with a | a
    · exact cube_inside W x a
    · exact h x a
  refine (m.compare (inside hi) (inside hj) sq ?_ ?_ test).2
  · have card := congrArg Multiset.card source
    have cs := m.change S
    have ct := m.change T
    simp only [gain,Multiset.card_add,Finset.card_val] at card cs ct ⊢
    omega
  · have total := congrArg Multiset.sum source
    rw [Multiset.sum_add,Multiset.sum_add] at total
    rw [Multiset.sum_add,Multiset.sum_add,sub_smul]
    linear_combination m.step S - m.step T + total

/-- First directed receiver comparison. -/
theorem Moves.receiver (m : Moves A E g f r) (h : Sends f R S i) :
    ¬ Test (r S) (r R) := by
  intro test
  have eq := m.compare_moves (I := 0) (J := {i}) (S := S) (T := R)
    (by simp) (by simpa using h.mem) (by rw [add_zero,Sends_source h])
    (by rw [add_zero]; exact (f S).val.nodup) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [← eq]; simp
  exact h.absent (by simpa using mem)

/-- A reverse test forces the receiver to gain the deleted index. -/
theorem Moves.receiver_adds (m : Moves A E g f r) (h : Sends f R S i)
    (test : Test (r R) (r S)) : i ∈ (f R).val := by
  by_contra absent
  have eq := m.compare_moves (I := {i}) (J := 0) (S := R) (T := S)
    (by simpa using h.mem) (by simp) (by rw [add_zero,Sends_source h])
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f R).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [eq]; simp
  exact h.absent (by simpa using mem)

/-- Directed sibling comparison. -/
theorem Moves.sibling (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Test (r S) (r T)) : j ∈ (f S).val := by
  by_contra absent
  have eq := m.compare_moves (I := {j}) (J := {i}) (S := S) (T := T)
    (by simpa using h'.mem) (by simpa using h.mem)
    (by rw [Sends_source h,Sends_source h']; abel)
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f S).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + ({j} : Multiset (ZMod N)) := by rw [← eq]; simp
  simp [h.absent,h.ne h' ne] at mem

/-- The arithmetic condition for the two simultaneous moves. -/
def Joint (a b t : Step) : Prop :=
  Test a b ∧ Test b a ∧ t ≠ a+b ∧ Test t (a+b)

instance (a b t : Step) : Decidable (Joint a b t) := by unfold Joint; infer_instance

private theorem count_val (U : Finset (ZMod N)) (x : ZMod N) :
    U.val.count x = if x ∈ U then 1 else 0 := by
  split
  · exact Multiset.count_eq_one_of_mem U.nodup (by assumption)
  · exact Multiset.count_eq_zero_of_notMem (by assumption)

/-- A missing triple intersection makes both moves applicable to
the full exterior word when the receiver move is reversed. -/
theorem sibling_payment (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (ij : j ∈ (f S).val) (ji : i ∈ (f T).val)
    (miss : ¬ ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val) :
    S.val.val + T.val.val + (f R).val.val ≤
      E.val + (f S).val.val + (f T).val.val + R.val.val := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,count_val]
  by_cases xe : x ∈ E
  · by_cases xr : x ∈ R.val
    · have xs : x ∈ S.val := h.source.symm ▸ mem_insert_of_mem xr
      have xt : x ∈ T.val := h'.source.symm ▸ mem_insert_of_mem xr
      have covered : x ∈ (f R).val → x ∈ (f S).val ∨ x ∈ (f T).val := by
        intro hx
        by_contra! rem
        exact miss ⟨x,xr,hx,rem⟩
      simp only [if_pos xe,if_pos xr,if_pos xs,if_pos xt]
      split_ifs <;> first | omega | grind
    · by_cases xi : x = i
      · subst x
        simp only [if_pos xe,if_neg xr,if_pos h.idx,if_neg (h'.other h ne.symm),if_pos ji]
        split_ifs <;> omega
      by_cases xj : x = j
      · subst x
        simp only [if_pos xe,if_neg xr,if_pos h'.idx,if_neg (h.other h' ne),if_pos ij]
        split_ifs <;> omega
      simp only [h.source,h'.source,mem_insert,xi,xj,xr,or_self,if_false,if_pos xe]
      split_ifs <;> omega
  · have no (Z : Cube E) : x ∉ Z.val := fun hx => xe (Deletion.subset Z hx)
    simp [no,xe]

/-- Joint payment forces a common extra deletion in the receiver. -/
theorem Moves.joint (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Joint (r S) (r T) (r R)) :
    ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val := by
  by_contra miss
  obtain ⟨a,b,c,t⟩ := test
  have le := sibling_payment h h' ne (m.sibling h h' ne a) (m.sibling h' h ne.symm b) miss
  let L := S.val.val + T.val.val + (f R).val.val
  let H := E.val + (f S).val.val + (f T).val.val + R.val.val
  let V := H-L
  have eq : V + L = H := Multiset.sub_add_cancel le
  have old : ∀ x ∈ E.val, x ∈ E := fun _ hx => hx
  have new : ∀ x ∈ V, x ∈ E := by
    intro x hx
    have mem : x ∈ H := Multiset.mem_of_le (Multiset.sub_le_self ..) hx
    simp only [H,Multiset.mem_add] at mem
    rcases mem with ((hx|hx)|hx)|hx
    · exact hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
  apply c
  refine (m.compare old new E.nodup ?_ ?_ t).1
  · have length := congrArg Multiset.card eq
    have cs := m.change S
    have ct := m.change T
    have cr := m.change R
    simp only [H,L,Multiset.card_add,Finset.card_val,gain,Prod.snd_add] at length cs ct cr ⊢
    omega
  · have total := congrArg Multiset.sum eq
    simp only [H,L,Multiset.sum_add] at total
    have add : value (r S + r T) = value (r S) + value (r T) := by
      simp only [value,Prod.fst_add,Prod.snd_add]
      ring
    rw [add,sub_smul,add_smul]
    linear_combination m.step R - m.step S - m.step T - total
end Research.Modulus.Path
