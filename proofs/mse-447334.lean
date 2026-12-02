import OMAStatements.S_mse_447334
import Mathlib

open OMA.S_mse_447334

namespace OMA.P_mse_447334

lemma good_mono {n e e' : ℕ} (h : Good n e) (hee : e ≤ e') : Good n e' := by
  intro n' hn'
  obtain ⟨p, p', hp, hp', h1, h2, h3, h4, h5⟩ := h n' hn'
  exact ⟨p, p', hp, hp', by omega, h2, by omega, h4, h5⟩

lemma good_self {n : ℕ} (hn : 1 ≤ n) : Good n n := by
  intro n' hn'
  exact ⟨1, n', one_pos, by omega, by omega, hn, by omega, le_rfl, Nat.coprime_one_left _⟩

/-- The prime attached to the pair `(i, j)`. -/
noncomputable def q (k : ℕ) (ij : ℕ × ℕ) : ℕ := Nat.nth Nat.Prime (ij.1 * (k + 1) + ij.2)

lemma q_prime (k : ℕ) (ij : ℕ × ℕ) : (q k ij).Prime := Nat.prime_nth_prime _

lemma q_inj (k : ℕ) {a b : ℕ × ℕ} (ha : a ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1))
    (hb : b ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1)) (h : q k a = q k b) : a = b := by
  have h' := Nat.nth_injective Nat.infinite_setOfPred_prime h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Finset.mem_product, Finset.mem_range] at ha hb
  have h'' : a1 * (k + 1) + a2 = b1 * (k + 1) + b2 := h'
  have e1 : a1 = b1 := by
    rcases lt_trichotomy a1 b1 with hlt | heq | hgt
    · exfalso
      have : (a1 + 1) * (k + 1) ≤ b1 * (k + 1) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · exact heq
    · exfalso
      have : (b1 + 1) * (k + 1) ≤ a1 * (k + 1) := Nat.mul_le_mul_right _ hgt
      nlinarith
  subst e1
  have e2 : a2 = b2 := by omega
  rw [e2]

lemma q_pairwise (k : ℕ) :
    Set.Pairwise (↑(Finset.range (k + 1) ×ˢ Finset.range (k + 1)) : Set (ℕ × ℕ))
      (Function.onFun Nat.Coprime (q k)) := by
  intro a ha b hb hab
  exact (Nat.coprime_primes (q_prime k a) (q_prime k b)).mpr
    (fun h => hab (q_inj k ha hb h))

lemma not_good (k N : ℕ) : ∃ n ≥ N, 1 ≤ n ∧ ¬ Good n k := by
  set t := Finset.range (k + 1) ×ˢ Finset.range (k + 1) with ht
  have hs : ∀ ij ∈ t, q k ij ≠ 0 := fun ij _ => (q_prime k ij).ne_zero
  obtain ⟨c1, hc1⟩ := Nat.chineseRemainderOfFinset (fun ij => ij.1) (q k) t hs (q_pairwise k)
  obtain ⟨c2, hc2⟩ := Nat.chineseRemainderOfFinset (fun ij => ij.2) (q k) t hs (q_pairwise k)
  set Q := ∏ ij ∈ t, q k ij with hQ
  have hQpos : 1 ≤ Q := Finset.one_le_prod' (fun ij _ => (q_prime k ij).one_lt.le)
  have hdvd : ∀ ij ∈ t, q k ij ∣ Q := fun ij hij => Finset.dvd_prod_of_mem _ hij
  refine ⟨c1 + (N + k + 1) * Q, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  set n := c1 + (N + k + 1) * Q with hn
  have hnk : k + 1 ≤ n := by nlinarith
  intro hG
  obtain ⟨p, p', -, -, h1, h2, h3, h4, h5⟩ := hG (c2 + n * Q) (by nlinarith)
  set n' := c2 + n * Q with hn'
  have hn'k : k ≤ n' := by nlinarith
  set i := n - p with hi
  set j := n' - p' with hj
  have hit : (i, j) ∈ t := by
    simp only [ht, Finset.mem_product, Finset.mem_range]; omega
  have hpi : p = n - i := by omega
  have hpj : p' = n' - j := by omega
  have shift : ∀ (c m : ℕ) (ij : ℕ × ℕ), ij ∈ t → c + m * Q ≡ c [MOD q k ij] := by
    intro c m ij hij
    have h0 : m * Q ≡ 0 [MOD q k ij] :=
      Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_left (hdvd _ hij) _)
    simpa using (Nat.ModEq.refl c).add h0
  have m1 : i ≡ n [MOD q k (i, j)] := ((shift c1 _ _ hit).trans (hc1 (i, j) hit)).symm
  have m2 : j ≡ n' [MOD q k (i, j)] := ((shift c2 _ _ hit).trans (hc2 (i, j) hit)).symm
  have d1 : q k (i, j) ∣ p := hpi ▸ (Nat.modEq_iff_dvd' (by omega)).mp m1
  have d2 : q k (i, j) ∣ p' := hpj ▸ (Nat.modEq_iff_dvd' (by omega)).mp m2
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, q_prime k (i, j), d1, d2⟩) h5

end OMA.P_mse_447334

open OMA.P_mse_447334 in
theorem OMA.solution : type_of% @OMA.S_mse_447334.main := by
  intro C N
  obtain ⟨n, hnN, hn1, hng⟩ := not_good C N
  refine ⟨n, hnN, ?_⟩
  apply Nat.lt_of_succ_le
  apply le_csInf ⟨n, good_self hn1⟩
  intro e he
  by_contra hlt
  exact hng (good_mono he (by omega))
