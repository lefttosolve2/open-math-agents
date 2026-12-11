import OMAStatements.S_oeis_a200918
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Basic

open OMA.S_oeis_a200918


private def evenStep (m r : ℕ) : ℕ := r ^ 2 % m

private def oddStep (m r : ℕ) : ℕ := (r ^ 2 % m * 3) % m

private theorem evenStep_ok (m n : ℕ) :
    evenStep m (3 ^ n % m) = 3 ^ (n + n) % m := by
  unfold evenStep
  rw [pow_two, pow_add]
  exact (Nat.mul_mod _ _ _).symm

private theorem oddStep_ok (m n : ℕ) :
    oddStep m (3 ^ n % m) = 3 ^ (n + n + 1) % m := by
  change (evenStep m (3 ^ n % m) * 3) % m = _
  rw [evenStep_ok, Nat.mod_mul_mod, pow_succ]

private def residue (m : ℕ) : ℕ :=
    oddStep m (oddStep m (evenStep m (evenStep m (oddStep m (oddStep m (evenStep m (oddStep m (oddStep m (evenStep m (evenStep m (oddStep m (oddStep m (evenStep m (oddStep m (evenStep m (oddStep m (oddStep m (oddStep m (3 % m)))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem residue_ok (m : ℕ) : residue m = 3 ^ 1006003 % m := by
  unfold residue
  rw [show 3 % m = 3 ^ (1 : ℕ) % m by rw [pow_one],
    oddStep_ok m 1,
    oddStep_ok m 3,
    oddStep_ok m 7,
    evenStep_ok m 15,
    oddStep_ok m 30,
    evenStep_ok m 61,
    oddStep_ok m 122,
    oddStep_ok m 245,
    evenStep_ok m 491,
    evenStep_ok m 982,
    oddStep_ok m 1964,
    oddStep_ok m 3929,
    evenStep_ok m 7859,
    oddStep_ok m 15718,
    oddStep_ok m 31437,
    evenStep_ok m 62875,
    evenStep_ok m 125750,
    oddStep_ok m 251500,
    oddStep_ok m 503001]

private theorem three_le : 3 ≤ (3 : ℕ) ^ 1006003 := by
  calc
    3 = (3 : ℕ) ^ 1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by decide)

private theorem residue_dvd (m : ℕ) :
    m ∣ 3 ^ 1006003 - 3 ↔ residue m = 3 % m := by
  rw [residue_ok, eq_comm]
  exact (Nat.modEq_iff_dvd' three_le).symm

private def valuation (q : ℕ) : ℕ :=
  if q = 2 then 3 else if q ∈ ({3, 7, 13, 19, 37, 757} : Finset ℕ) then 1 else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem finiteCheck : ∀ q : Fin 758, q.val.Prime →
    residue (1006003 ^ 2 * q.val ^ valuation q.val) =
      3 % (1006003 ^ 2 * q.val ^ valuation q.val) ∧
    residue (1006003 ^ 2 * q.val ^ (valuation q.val + 1)) ≠
      3 % (1006003 ^ 2 * q.val ^ (valuation q.val + 1)) := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a200918.main := by
  have hd : 1006003 ^ 2 ∣ (3 : ℕ) ^ 1006003 - 3 := (residue_dvd _).2 (by decide)
  refine ⟨hd, ?_⟩
  intro q hq hbound e
  change q ^ e ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 ↔ e ≤ valuation q
  obtain ⟨h1, h2⟩ := finiteCheck ⟨q, Nat.lt_succ_of_le hbound⟩ hq
  have hpos : q ^ valuation q ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 :=
    (Nat.dvd_div_iff_mul_dvd hd).2 ((residue_dvd _).2 h1)
  have hneg : ¬ q ^ (valuation q + 1) ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 :=
    fun h => h2 ((residue_dvd _).1 ((Nat.dvd_div_iff_mul_dvd hd).1 h))
  constructor
  · intro h
    by_contra hlt
    exact hneg (dvd_trans (Nat.pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))) h)
  · intro h
    exact dvd_trans (Nat.pow_dvd_pow q h) hpos
