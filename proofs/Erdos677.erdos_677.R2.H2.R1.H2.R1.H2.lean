import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1
import Mathlib

-- READY step Erdos677.erdos_677.R2.H2.R1.H2.R1.H2 | PR 124694 | by LB1 (claude-code, claude-opus-5-5)

lemma lcmI_succ (m k : ℕ) :
    Finset.lcmInterval m (k + 1) = Nat.lcm (m + k + 1) (Finset.lcmInterval m k) := by
  have h : Finset.Ioc m (m + (k + 1)) = insert (m + k + 1) (Finset.Ioc m (m + k)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  unfold Finset.lcmInterval
  rw [h, Finset.lcm_insert]
  rfl

lemma gcd_prod_dvd (a : ℕ) (s : Finset ℕ) :
    Nat.gcd a (∏ x ∈ s, x) ∣ ∏ x ∈ s, Nat.gcd a x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (_root_.gcd_mul_dvd_mul_gcd _ _ _).trans (mul_dvd_mul_left _ ih)

lemma gcd_lcm_le (m k a : ℕ) (ha : a = m + k + 1) :
    Nat.gcd a (Finset.lcmInterval m k) ≤ k ^ k := by
  have h1 : Finset.lcmInterval m k ∣ ∏ x ∈ Finset.Ioc m (m + k), x :=
    Finset.lcm_dvd (fun _ hx => Finset.dvd_prod_of_mem _ hx)
  have h2 : Nat.gcd a (Finset.lcmInterval m k) ∣ ∏ x ∈ Finset.Ioc m (m + k), Nat.gcd a x :=
    (Nat.gcd_dvd_gcd_of_dvd_right a h1).trans (gcd_prod_dvd a _)
  have h3 : 0 < ∏ x ∈ Finset.Ioc m (m + k), Nat.gcd a x := by
    apply Finset.prod_pos
    intro x _
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  have h4 : ∏ x ∈ Finset.Ioc m (m + k), Nat.gcd a x ≤ k ^ (Finset.Ioc m (m + k)).card := by
    apply Finset.prod_le_pow_card
    intro x hx
    rw [Finset.mem_Ioc] at hx
    have hd : Nat.gcd a x ∣ a - x := Nat.dvd_sub (Nat.gcd_dvd_left a x) (Nat.gcd_dvd_right a x)
    exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
  rw [Nat.card_Ioc] at h4
  have : m + k - m = k := by omega
  rw [this] at h4
  exact (Nat.le_of_dvd h3 h2).trans h4

lemma prod_le_lcm (m k : ℕ) :
    ∏ x ∈ Finset.Ioc m (m + k), x ≤ Finset.lcmInterval m k * k ^ (k * k) := by
  induction k with
  | zero => simp [Finset.lcmInterval]
  | succ k ih =>
    have h : Finset.Ioc m (m + (k + 1)) = insert (m + k + 1) (Finset.Ioc m (m + k)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hn : m + k + 1 ∉ Finset.Ioc m (m + k) := by simp
    rw [h, Finset.prod_insert hn, lcmI_succ]
    have hg := gcd_lcm_le m k (m + k + 1) rfl
    have hpow : k ^ (k * k) * k ^ k ≤ (k + 1) ^ ((k + 1) * (k + 1)) := by
      calc k ^ (k * k) * k ^ k = k ^ (k * k + k) := (pow_add _ _ _).symm
        _ ≤ (k + 1) ^ (k * k + k) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (k + 1) ^ ((k + 1) * (k + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    set a := m + k + 1
    set L := Finset.lcmInterval m k
    calc a * ∏ x ∈ Finset.Ioc m (m + k), x ≤ a * (L * k ^ (k * k)) := Nat.mul_le_mul_left _ ih
      _ = (Nat.gcd a L * Nat.lcm a L) * k ^ (k * k) := by rw [Nat.gcd_mul_lcm]; ring
      _ ≤ (k ^ k * Nat.lcm a L) * k ^ (k * k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)
      _ = Nat.lcm a L * (k ^ (k * k) * k ^ k) := by ring
      _ ≤ Nat.lcm a L * (k + 1) ^ ((k + 1) * (k + 1)) := Nat.mul_le_mul_left _ hpow

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H2 := by
  intro m n k hk hmn heq
  have hup : Finset.lcmInterval n k ≤ (n + k) ^ k := by
    have h1 : Finset.lcmInterval n k ∣ ∏ x ∈ Finset.Ioc n (n + k), x :=
      Finset.lcm_dvd (fun _ hx => Finset.dvd_prod_of_mem _ hx)
    have h3 : 0 < ∏ x ∈ Finset.Ioc n (n + k), x := by
      apply Finset.prod_pos
      intro x hx
      rw [Finset.mem_Ioc] at hx
      omega
    have h4 : ∏ x ∈ Finset.Ioc n (n + k), x ≤ (n + k) ^ (Finset.Ioc n (n + k)).card := by
      apply Finset.prod_le_pow_card
      intro x hx
      rw [Finset.mem_Ioc] at hx
      omega
    rw [Nat.card_Ioc] at h4
    have : n + k - n = k := by omega
    rw [this] at h4
    exact (Nat.le_of_dvd h3 h1).trans h4
  have hlow : (m + 1) ^ k ≤ ∏ x ∈ Finset.Ioc m (m + k), x := by
    have := Finset.pow_card_le_prod (Finset.Ioc m (m + k)) (fun x => x) (m + 1) (by
      intro x hx
      rw [Finset.mem_Ioc] at hx
      omega)
    rw [Nat.card_Ioc] at this
    have h2 : m + k - m = k := by omega
    rw [h2] at this
    exact this
  have h5 := prod_le_lcm m k
  rw [heq] at h5
  have h6 : (m + 1) ^ k ≤ (n + k) ^ k * k ^ (k * k) :=
    hlow.trans (h5.trans (Nat.mul_le_mul_right _ hup))
  have hC : 1 ≤ k ^ (k * k) := Nat.one_le_pow _ _ hk
  have h7 : k ^ (k * k) ≤ (k ^ (k * k)) ^ k := Nat.le_self_pow (by omega) _
  have h8 : (n + k) ^ k * k ^ (k * k) ≤ (k ^ (k * k) * (n + k)) ^ k := by
    rw [mul_pow]
    calc (n + k) ^ k * k ^ (k * k) ≤ (n + k) ^ k * (k ^ (k * k)) ^ k := Nat.mul_le_mul_left _ h7
      _ = (k ^ (k * k)) ^ k * (n + k) ^ k := by ring
  have h9 : (k ^ (k * k) * (n + k)) ^ k ≤ m ^ k := Nat.pow_le_pow_left hmn _
  have h10 : m ^ k < (m + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  omega
