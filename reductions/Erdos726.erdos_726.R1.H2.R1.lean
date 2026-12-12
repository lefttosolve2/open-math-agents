import OMAReductions.R_Erdos726_erdos_726_R1

-- Credit: @billylubanski
-- The dyadic discrepancy is needed only up to the square root of x.
-- Above this threshold positivity and a bounded-error Mertens estimate suffice.
namespace OMA.R_Erdos726_erdos_726_R1_H2_R1
open Finset Real

def H1 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n →
    |(∑ p ∈ (range (2^n + 1)).filter Nat.Prime, (1:ℝ) / p) - log n| ≤ A

-- The right side is C / (i * (i+1)). Only complete blocks are required.
-- In particular no estimate for a prime interval abutting x is assumed.
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ x : ℕ, 2^k ≤ x → x < 2^(k+1) →
    ∀ i : ℕ, k.sqrt.sqrt^3 ≤ i → i < k / 2 →
    |(∑ p ∈ (range (2^(i+1)+1)).filter (fun p : ℕ => (p.Prime ∧
        (p:ℝ)/2 < ((x%p:ℕ):ℝ)) ∧ 2^i < p), (1:ℝ) / p) -
      (∑ p ∈ (range (2^(i+1)+1)).filter (fun p : ℕ => p.Prime ∧ 2^i < p),
        (1:ℝ) / p) / 2| ≤ C / i - C / ((i:ℝ)+1)

lemma diff (P : ℕ → Prop) [DecidablePred P] {m n : ℕ} (h : m ≤ n) :
    (∑ p ∈ (range (n+1)).filter (fun p => P p ∧ m < p), (1:ℝ) / p) =
    (∑ p ∈ (range (n+1)).filter P, (1:ℝ) / p) -
    (∑ p ∈ (range (m+1)).filter P, (1:ℝ) / p) := by
  have hu : (range (n+1)).filter (fun p => P p ∧ m < p) ∪
      (range (m+1)).filter P = (range (n+1)).filter P := by
    ext p
    simp only [mem_union, mem_filter, mem_range]
    by_cases hp : P p <;> simp [hp]; omega
  have hd : Disjoint ((range (n+1)).filter (fun p => P p ∧ m < p))
      ((range (m+1)).filter P) := by
    simp only [disjoint_left, mem_filter, mem_range]
    intro p hp hq
    omega
  apply eq_sub_iff_add_eq.mpr
  rw [← sum_union hd, hu]

lemma telescoped (F : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    {t m : ℕ} (ht : 1 ≤ t) (hm : t ≤ m)
    (h : ∀ i : ℕ, t ≤ i → i < m → |F (i+1) - F i| ≤ C / i - C / ((i:ℝ)+1)) :
    |F m - F t| ≤ C := by
  suffices |F m - F t| ≤ C / t - C / m by
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    have hc' := div_le_self hc ht'
    linarith [show 0 ≤ C / (m:ℝ) by positivity]
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hi := ih (fun i hi hi' => h i hi (by omega))
    have hj := h n hn (by omega)
    rw [Nat.cast_succ]
    linarith [abs_sub_le (F (n+1)) (F n) (F t)]

lemma cuts (k : ℕ) (hk : 4096 ≤ k) :
    let s := k.sqrt.sqrt
    1 ≤ s^3 ∧ s^3 ≤ k/2 ∧ (k+3)^4 ≤ 2^(s^3) ∧
    3/4 * log k - 3 * log 2 ≤ log ((s^3 : ℕ) : ℝ) ∧
    log ((s^3 : ℕ) : ℝ) ≤ 3/4 * log k := by
  let s := k.sqrt.sqrt
  have hl : s^4 ≤ k := by
    calc
      s^4 = (s*s)^2 := by ring
      _ ≤ k.sqrt^2 := Nat.pow_le_pow_left (Nat.sqrt_le _) 2
      _ ≤ k := by simpa [pow_two] using Nat.sqrt_le k
  have hu : k < (s+1)^4 := by
    have h : k.sqrt + 1 ≤ (s+1)^2 := Nat.lt_succ_sqrt' _
    calc
      k < (k.sqrt+1)^2 := Nat.lt_succ_sqrt' k
      _ ≤ ((s+1)^2)^2 := Nat.pow_le_pow_left h _
      _ = (s+1)^4 := by ring
  have hs : 8 ≤ s := by
    by_contra! h
    have := Nat.pow_le_pow_left (show s + 1 ≤ 8 by omega) 4
    omega
  have h1 : 1 ≤ s^3 := by exact Nat.one_le_pow 3 s (by omega)
  have h2 : s^3 ≤ k / 2 := by
    have : s^3 * 2 ≤ s^4 := by rw [show s^4 = s^3*s by ring]; gcongr; omega
    omega
  have h3 : (k+3)^4 ≤ 2^(s^3) := by
    have ha : k+3 ≤ (s+2)^4 := by nlinarith [show 0 ≤ s^3 by omega]
    have hb : s+2 ≤ 2^(s+1) := Nat.lt_two_pow_self
    have hc : (s+1)*4*4 ≤ s^3 := by
      have : 8^2 ≤ s^2 := Nat.pow_le_pow_left hs _
      nlinarith [Nat.mul_le_mul_right s this]
    calc
      (k+3)^4 ≤ ((2^(s+1))^4)^4 := Nat.pow_le_pow_left (ha.trans (Nat.pow_le_pow_left hb _)) _
      _ = 2^((s+1)*4*4) := by rw [pow_mul, pow_mul]
      _ ≤ 2^(s^3) := Nat.pow_le_pow_right (by decide) hc
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hu' : (k:ℝ) ≤ (2*(s:ℝ))^4 := by
    exact_mod_cast hu.le.trans (Nat.pow_le_pow_left (show s+1 ≤ 2*s by omega) 4)
  have hl' : (s:ℝ)^4 ≤ k := by exact_mod_cast hl
  have a := log_le_log hk' hu'
  have b := log_le_log (by positivity) hl'
  rw [log_pow, log_mul (by norm_num) hs'.ne'] at a
  rw [log_pow] at b
  refine ⟨h1,h2,h3,?_⟩
  change _ ≤ log ((s^3 : ℕ) : ℝ) ∧ log ((s^3 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_pow, log_pow]
  norm_num at a b ⊢
  constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Erdos726_erdos_726_R1.H2 := by
  rintro ⟨A,hA,hM⟩ ⟨C,hC,K,hD⟩ ε hε
  have hlim : Filter.Tendsto (fun n : ℕ => log n) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Filter.eventually_ge_atTop ((C+3*A+4*log 2+2*log 3)/ε)))
  refine ⟨max 4096 (max K N), ?_⟩
  intro k hk j
  let x := 2^k + j*(k+1)^2
  let t := k.sqrt.sqrt^3
  let m := k / 2
  have hk' : 4096 ≤ k := by omega
  obtain ⟨ht,htm,hB,htl,htu⟩ := cuts k hk'
  have hm : 1 ≤ m := ht.trans htm
  have hx : 2^k ≤ x := Nat.le_add_right _ _
  intro _ _ _ hx'
  change x < 2^(k+1) at hx'
  have hmx : 2^m ≤ x := (Nat.pow_le_pow_right (by decide) (show m ≤ k by omega)).trans hx
  have htx : 2^t ≤ x := (Nat.pow_le_pow_right (by decide) htm).trans hmx
  let P := fun p : ℕ => p.Prime ∧ (p:ℝ)/2 < ((x%p:ℕ):ℝ)
  let U := fun n : ℕ => ∑ p ∈ (range (2^n+1)).filter Nat.Prime, (1:ℝ)/p
  let S := fun y : ℕ => ∑ p ∈ (range (y+1)).filter P, (1:ℝ)/p
  have hdisc : |(S (2^m) - U m / 2) - (S (2^t) - U t / 2)| ≤ C := by
    apply telescoped (fun i => S (2^i) - U i / 2) hC ht htm
    intro i hi hi'
    have hi2 : 2^i ≤ (2:ℕ)^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hd := hD k (by omega) x hx hx' i hi hi'
    rw [diff P hi2, diff Nat.Prime hi2] at hd
    change |S (2^(i+1)) - S (2^i) - (U (i+1) - U i) / 2| ≤ _ at hd
    convert hd using 2
    ring
  have htail : 0 ≤ S x - S (2^m) ∧ S x - S (2^m) ≤ U (k+1) - U m := by
    have hmm : 2^m ≤ (2:ℕ)^(k+1) := hmx.trans hx'.le
    dsimp only [S,U]
    rw [← diff P hmx, ← diff Nat.Prime hmm]
    constructor
    · exact sum_nonneg fun _ _ => by positivity
    · apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
      intro p hp
      simp only [mem_filter, mem_range] at hp ⊢
      exact ⟨by omega,hp.2.1.1,hp.2.2⟩
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hmk := log_le_log hkR (show (k:ℝ) ≤ 3*(m:ℝ) by
    exact_mod_cast (show k ≤ 3*m by omega))
  have hkk := log_le_log (show 0 < ((k+1:ℕ):ℝ) by positivity)
    (show ((k+1:ℕ):ℝ) ≤ 2*(k:ℝ) by exact_mod_cast (show k+1 ≤ 2*k by omega))
  rw [log_mul (by norm_num) hm'.ne'] at hmk
  rw [log_mul (by norm_num) hkR.ne'] at hkk
  have hmt : |U t - log t| ≤ A := hM t ht
  have hmm : |U m - log m| ≤ A := hM m hm
  have hmp : |U (k+1) - log ((k+1:ℕ):ℝ)| ≤ A := hM (k+1) (by omega)
  have hb := (div_le_iff₀ hε).mp (hN k (by omega))
  have heq : (range (x+1)).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)/2 < ((x%p:ℕ):ℝ) ∧
      (k+3)^4 < p ∧ 2^t < p) = (range (x+1)).filter (fun p => P p ∧ 2^t < p) := by
    ext p
    simp only [mem_filter, P, and_assoc]
    apply and_congr_right'
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,
      fun h => ⟨h.1,h.2.1,lt_of_le_of_lt hB h.2.2,h.2.2⟩⟩
  change |(∑ p ∈ (range (x+1)).filter (fun p : ℕ => p.Prime ∧
    (p:ℝ)/2 < ((x%p:ℕ):ℝ) ∧ (k+3)^4 < p ∧ 2^t < p), (1:ℝ)/p) -
    1/8*log k| ≤ ε*log k
  rw [heq, diff P htx]
  change |S x - S (2^t) - 1/8*log k| ≤ ε*log k
  change 3/4 * log k - 3 * log 2 ≤ log t at htl
  change log t ≤ 3/4 * log k at htu
  change C+3*A+4*log 2+2*log 3 ≤ log k * ε at hb
  rw [abs_le] at hdisc hmt hmm hmp ⊢
  have h2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h3 := log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  constructor <;> linarith only [hdisc.1,hdisc.2,htail.1,htail.2,hmt.1,hmt.2,hmm.1,
    hmm.2,hmp.2,hmk,hkk,htl,htu,hb,h2,h3,hA]

end OMA.R_Erdos726_erdos_726_R1_H2_R1
