import FormalOptimum.TwoCycles
import FormalOptimum.PairOrbit

/-! Every cycle length divides the order of 2 modulo the odd part. A maximal cycle is unique. -/
namespace FormalOptimum

open Finset Research.Modulus
noncomputable section
open scoped Classical
variable {M n j : ℕ} {A : Finset (ZMod M)} {u v : ZMod M}

open Orbit Deletion
variable {C D S T : Finset (ZMod M)} {g x y z : ZMod M}


variable {r : ℕ}

lemma mersenne_dvd
    (div : 2^n-1 ∣ 2^r-1) : n ∣ r := by
  have eq := Nat.gcd_eq_left div
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at eq
  have first := Nat.one_le_pow n 2 (by decide)
  have second := Nat.one_le_pow (n.gcd r) 2 (by decide)
  have same := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (show 2^(n.gcd r) = 2^n by omega)
  exact Nat.gcd_eq_left_iff_dvd.mp same

lemma Centered.divides [NeZero M] (h : Centered A u C)
    (form : M = 2^j*(2^r-1)) : C.card ∣ r := by
  obtain ⟨g,hg⟩ := h.some_label
  have full : 2^C.card-1 ∣ M := by
    rw [← core_order h.stable hg,Nat.add_sub_cancel]
    exact Orbit.order_divides g
  have pos := card_pos.mpr h.some_label
  exact mersenne_dvd ((mersenne_coprime pos j).symm.dvd_of_dvd_mul_left
    (full.trans (dvd_of_eq form)))

theorem maximal_unique [NeZero M] (h : Centered A u C)
    (form : M = 2^j*(2^C.card-1)) (p : Centered A v D) : u = v ∧ C = D := by
  apply (same_or_coprime h p).resolve_right
  intro cop
  have div := p.divides form
  have one := cop.symm.eq_one_of_dvd div
  have large := p.large
  omega

lemma many_cycle (hn : 3 ≤ n) (small : 2^j ≤ n) : 2 ≤ n-j := by
  have more := two_pow_strict_above hn
  by_contra! h
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show n-1 ≤ j by omega)
  omega

/-- The suffix of the binary construction. -/
def suffix (n j M : ℕ) :=
  (range (n-j)).image (fun i => (2 : ZMod M)^(j+i))

lemma suffix_mem : x ∈ suffix n j M ↔ ∃ i < n-j, (2 : ZMod M)^(j+i) = x := by
  simp [suffix]

lemma suffix_stable (eq : M + 2^j = 2^n) (hj : j < n) :
    (suffix n j M).image (fun x => x+x) = suffix n j M := by
  symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro z hz
  obtain ⟨i,hi,rfl⟩ := suffix_mem.mp hz
  cases i with
  | zero =>
    refine mem_image.mpr ⟨_,suffix_mem.mpr ⟨n-j-1,by omega,rfl⟩,?_⟩
    rw [← two_mul,← pow_succ',show j+(n-j-1)+1 = n by omega,binary_wrap eq,Nat.add_zero]
  | succ i =>
    refine mem_image.mpr ⟨_,suffix_mem.mpr ⟨i,by omega,rfl⟩,?_⟩
    rw [← two_mul,← pow_succ',Nat.add_assoc]

lemma suffix_card (eq : M + 2^j = 2^n) (small : 2^j ≤ n) : (suffix n j M).card = n-j := by
  have card := binaryCoins_card_of_large (large_binary_modulus eq (deficit_lt small))
  have distinct : Set.InjOn (fun i => (2 : ZMod M)^i) ↑(range n) :=
    card_image_iff.mp (card.trans (card_range _).symm)
  rw [suffix,card_image_of_injOn,card_range]
  intro a ha b hb e
  have := mem_range.mp ha
  have := mem_range.mp hb
  exact Nat.add_left_cancel (distinct (mem_range.mpr (by omega : j+a < n))
    (mem_range.mpr (by omega : j+b < n)) e)

lemma binary_centered (hn : 3 ≤ n) (eq : M+2^j = 2^n) (small : 2^j ≤ n) :
    Centered (binaryCoins n M) 0 (suffix n j M) := by
  refine ⟨valid_binary_of_deficit (by omega) eq small,?_,?_,suffix_stable eq (deficit_lt small)⟩
  · rw [suffix_card eq small]
    exact many_cycle hn small
  intro x hx
  obtain ⟨i,hi,rfl⟩ := suffix_mem.mp hx
  rw [add_zero]
  exact mem_binaryCoins.mpr ⟨j+i,by omega,rfl⟩

end
#print axioms maximal_unique
#print axioms binary_centered
end FormalOptimum
