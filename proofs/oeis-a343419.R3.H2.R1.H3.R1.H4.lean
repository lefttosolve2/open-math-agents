import OMAReductions.R_oeis_a343419_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266134
noncomputable section
open scoped Classical
namespace Agg343

def L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
def center (n : ℕ) := (L n).filter fun x => n = 2*x.1+2
def upper (n : ℕ) := (L n).filter fun x => n < 2*x.1

lemma mem_L {n : ℕ} {x : ℕ × ℕ} :
    x ∈ L n ↔ 1 ≤ x.1 ∧ x.1 ≤ n-2 ∧ 1 ≤ x.2 ∧ x.2 ≤ n-2 ∧ n+1 < x.1+x.2 ∧ x.1 < x.2 := by
  simp only [L,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,and_assoc]


set_option maxHeartbeats 2000000 in
theorem bookkeeping (n : ℕ) (X P D Y Z : ℕ → ℕ → ℕ)
    (splitX : ∀ m b, (m,b) ∈ L n → X m b = P m b + D m b)
    (high : ∀ m b, (m,b) ∈ L n → n < 2*m → X m b ≤ Y m b)
    (equal : ∀ m b, (m,b) ∈ L n → n = 2*m → P m b ≤ Y m b)
    (odd : ∀ m b, (m,b) ∈ L n → n = 2*m+1 → D m b = 0)
    (hp : ∀ m b, (m,b) ∈ L n → 2*m < n → P m b ≤ Z m b)
    (hd : ∀ m b, (m,b) ∈ L n → 2*m ≤ n → D m b ≤ Z m b)
    (bd : ∀ m b, (m,b) ∈ L n → 2*m+3 ≤ n → b = n-2 → X m b ≤ Z m b)
    (shift : ∀ m b, (m,b) ∈ L n → b < n-2 → Z m b = Y (m+1) (b+1))
    (spill : (∑ x ∈ center n, D x.1 x.2) ≤ ∑ x ∈ upper n, Z x.1 x.2) :
    (∑ x ∈ L n, X x.1 x.2) ≤ ∑ x ∈ L n, (Z x.1 x.2 + Y x.1 x.2) := by
  let move (x : ℕ × ℕ) := (x.1+1,x.2+1)
  let fromLow (x : ℕ × ℕ) := 2*x.1+3 ≤ n ∧ x.2 < n-2
  let ordinaryZ (x : ℕ × ℕ) := if n < 2*x.1 then 0 else Z x.1 x.2
  let ordinaryY (x : ℕ × ℕ) := if 2*x.1 < n then 0 else Y x.1 x.2
  let extraZ (x : ℕ × ℕ) := if n = 2*x.1+2 then D x.1 x.2 else 0
  let extraY (x : ℕ × ℕ) := if fromLow x then Y (x.1+1) (x.2+1) else 0
  have pay (x : ℕ × ℕ) (hx : x ∈ L n) :
      X x.1 x.2 ≤ ordinaryZ x + extraZ x + (ordinaryY x + extraY x) := by
    rcases x with ⟨m,b⟩
    have ix := mem_L.mp hx
    dsimp only at ix
    have split := splitX m b hx
    dsimp only [ordinaryZ,ordinaryY,extraZ,extraY,fromLow]
    by_cases gt : n < 2*m
    · have := high m b hx gt
      rw [if_neg (show ¬2*m<n by omega)]
      omega
    have neg := hd m b hx (by omega)
    rw [if_neg gt]
    by_cases eq : n = 2*m
    · have := equal m b hx eq
      rw [if_neg (show ¬2*m<n by omega)]
      omega
    have pos := hp m b hx (by omega)
    by_cases first : n = 2*m+1
    · have := odd m b hx first
      omega
    by_cases second : n = 2*m+2
    · rw [if_pos second]
      omega
    have low : 2*m+3 ≤ n := by omega
    by_cases last : b = n-2
    · have := bd m b hx low last
      omega
    have room : b < n-2 := by omega
    have := shift m b hx room
    rw [if_pos (And.intro low room)]
    omega
  have totalZ :
      (∑ x ∈ L n, ordinaryZ x) + (∑ x ∈ L n, extraZ x) ≤ ∑ x ∈ L n, Z x.1 x.2 := by
    have unused : (∑ x ∈ L n, extraZ x) ≤ ∑ x ∈ upper n, Z x.1 x.2 := by
      simpa only [center,Finset.sum_filter,extraZ] using spill
    apply le_trans (Nat.add_le_add_left unused _)
    unfold upper
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [ordinaryZ]
    split <;> omega
  have totalY :
      (∑ x ∈ L n, ordinaryY x) + (∑ x ∈ L n, extraY x) ≤ ∑ x ∈ L n, Y x.1 x.2 := by
    let low := (L n).filter fromLow
    have inject : Set.InjOn move ↑low := by
      intro x _ y _ same
      apply Prod.ext
      · exact Nat.add_right_cancel (congrArg Prod.fst same : x.1+1 = y.1+1)
      · exact Nat.add_right_cancel (congrArg Prod.snd same : x.2+1 = y.2+1)
    have sub : low.image move ⊆ (L n).filter (fun x => 2*x.1<n) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨mem,lo,room⟩ := Finset.mem_filter.mp hx
      have ix := mem_L.mp mem
      simp only [Finset.mem_filter,mem_L,move]
      omega
    have unused : (∑ x ∈ L n, extraY x) ≤
        ∑ x ∈ (L n).filter (fun x => 2*x.1<n), Y x.1 x.2 := by
      have h : (∑ x ∈ low.image move, Y x.1 x.2) ≤
          ∑ x ∈ (L n).filter (fun x => 2*x.1<n), Y x.1 x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_image inject] at h
      simpa only [low,Finset.sum_filter,move,extraY] using h
    apply le_trans (Nat.add_le_add_left unused _)
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [ordinaryY]
    split <;> omega
  have paid := Finset.sum_le_sum pay
  simp only [Finset.sum_add_distrib] at paid ⊢
  exact paid.trans (Nat.add_le_add totalZ totalY)

end Agg343
end

theorem OMA.solution : OMA.R_oeis_a343419_R3_H2_R1_H3_R1.H4 :=
  Agg343.bookkeeping
