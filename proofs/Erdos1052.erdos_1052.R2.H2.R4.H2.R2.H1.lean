import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2
import Mathlib

/-! Construct the recursive prime-expansion homomorphisms F and G via the odd-part forest. -/

namespace R4H2R2H1Proof

private theorem half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1 + p = 2 * ((1 + p) / 2) := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

private theorem forest_exists : ∃ T : ℕ →* ℕ, T 2 = 2 ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      ⟨p, by omega⟩ * 2 *
        (((1 + p) / 2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t, ha]
      by_cases hb : b = 0
      · simp [t, hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t, hp.ne_zero, Nat.primeFactorsList_prime hp]
  have htwo : T 2 = 2 := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T, htwo, ?_, ?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t, hn]
  · intro p hp h
    have hh : (1 + p) / 2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = p * (2 * t ((1 + p) / 2))
    simp only [t, if_neg hh]
    exact Nat.mul_assoc p 2 _

private theorem odd_ordCompl_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ordCompl[2] p = p :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd p Nat.prime_two).mpr <|
    Or.inr fun hd => (by omega : p ≠ 2) ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm

private theorem dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → f p = f (1 + p)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega), half_eq hp (by omega), map_mul, h2]
      have := ih ((1 + n) / 2) (by omega)
      omega
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d * (n / d) := he.symm
           _ ≤ f d * f (n / d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
           _ = f n := by rw [← map_mul, he]

end R4H2R2H1Proof

open R4H2R2H1Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2.H1 := by
  obtain ⟨T, hT2, hTnz, hTstep⟩ := forest_exists
  let f (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ (T n).factorization 2
  let F : ℕ →* ℕ := {
    toFun := f
    map_one' := by simp [f]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [f, ha]
      by_cases hb : b = 0
      · simp [f, hb]
      simp [f, ha, hb, mul_ne_zero ha hb, Nat.factorization_mul (hTnz a ha) (hTnz b hb), pow_add] }
  have hF_apply {n : ℕ} (hn : n ≠ 0) : F n = 2 ^ (T n).factorization 2 := if_neg hn
  have hF2 : F 2 = 2 := by
    rw [hF_apply (by decide), hT2, Nat.prime_two.factorization_self, pow_one]
  have hFstep (p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) : F p = F (1 + p) := by
    rw [hF_apply hp.ne_zero, hF_apply (by omega), hTstep p hp h3,
      Nat.factorization_mul hp.ne_zero (hTnz (1 + p) (by omega)), Finsupp.add_apply]
    simp [hp.factorization, show p ≠ 2 by omega]
  have hFdom (n : ℕ) : n ≤ F n := dominates F hF2 hFstep n
  let D (n : ℕ) : ℕ := ordCompl[2] (T n)
  have hDnz {n : ℕ} (hn : n ≠ 0) : D n ≠ 0 := (Nat.ordCompl_pos 2 (hTnz n hn)).ne'
  have hD1 : D 1 = 1 := by
    dsimp [D]
    rw [map_one]
    simp
  have hD2 : D 2 = 1 := by
    dsimp [D]
    rw [hT2]
    simp [Nat.prime_two.factorization_self]
  have hDmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : D (a * b) = D a * D b := by
    dsimp [D]
    rw [map_mul, Nat.ordCompl_mul]
  have hDstep {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) : D p = p * D (1 + p) := by
    dsimp [D]
    rw [hTstep p hp h3, Nat.ordCompl_mul, odd_ordCompl_prime hp h3]
  let g (r n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ ((D n).primeFactorsList.count r)
  let G (r : ℕ) : ℕ →* ℕ := {
    toFun := g r
    map_one' := by simp [g, hD1]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [g, ha]
      by_cases hb : b = 0
      · simp [g, hb]
      simp only [g, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      have hperm : ((D (a * b)).primeFactorsList).Perm
          ((D a).primeFactorsList ++ (D b).primeFactorsList) := by
        rw [hDmul ha hb]
        exact Nat.perm_primeFactorsList_mul (hDnz ha) (hDnz hb)
      have hcnt := List.perm_iff_count.mp hperm r
      rw [List.count_append] at hcnt
      rw [hcnt, pow_add] }
  have hG_apply (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
      G r n = 2 ^ ((D n).primeFactorsList.count r) := if_neg hn
  have hG2 (r : ℕ) : G r 2 = 1 := by
    rw [hG_apply r (by decide), hD2]
    simp
  have hGpos (r n : ℕ) (hn : 0 < n) : 0 < G r n := by
    rw [hG_apply r hn.ne']
    positivity
  have hGstep (r p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) :
      G r p = (if p = r then 2 else 1) * G r (1 + p) := by
    rw [hG_apply r hp.ne_zero, hG_apply r (by omega)]
    have hperm : ((D p).primeFactorsList).Perm
        (p.primeFactorsList ++ (D (1 + p)).primeFactorsList) := by
      rw [hDstep hp h3]
      exact Nat.perm_primeFactorsList_mul hp.ne_zero (hDnz (by omega))
    have hcnt := List.perm_iff_count.mp hperm r
    rw [Nat.primeFactorsList_prime hp, List.singleton_append, List.count_cons] at hcnt
    rw [hcnt, add_comm, pow_add]
    by_cases hpr : p = r
    · subst hpr; simp
    · simp [hpr]
  let M (n : ℕ) : ℕ := (((D n).primeFactorsList).map (fun p => p + 1)).prod
  have hM1 : M 1 = 1 := by simp [M, hD1]
  have hM2 : M 2 = 1 := by simp [M, hD2]
  have hMmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : M (a * b) = M a * M b := by
    dsimp [M]
    have hperm : ((D (a * b)).primeFactorsList).Perm
        ((D a).primeFactorsList ++ (D b).primeFactorsList) := by
      rw [hDmul ha hb]
      exact Nat.perm_primeFactorsList_mul (hDnz ha) (hDnz hb)
    rw [((hperm.map (fun p => p + 1)).prod_eq), List.map_append, List.prod_append]
  have hMstep {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) : M p = (p + 1) * M (1 + p) := by
    dsimp [M]
    have hperm : ((D p).primeFactorsList).Perm
        (p.primeFactorsList ++ (D (1 + p)).primeFactorsList) := by
      rw [hDstep hp h3]
      exact Nat.perm_primeFactorsList_mul hp.ne_zero (hDnz (by omega))
    rw [((hperm.map (fun x => x + 1)).prod_eq), Nat.primeFactorsList_prime hp]
    simp
  have hexpand : ∀ n : ℕ, 0 < n → n * M n = T n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hle2 : n ≤ 2
      · interval_cases n
        · simp [hM1]
        · simp [hM2, hT2]
      by_cases hp : Nat.Prime n
      · have h3 : 3 ≤ n := by omega
        let q := (1 + n) / 2
        have hq_pos : 0 < q := by dsimp [q]; omega
        have hq_lt : q < n := by dsimp [q]; omega
        have h1n : 1 + n = 2 * q := half_eq hp h3
        have ihq := ih q hq_lt hq_pos
        rw [hMstep hp h3, h1n, hMmul (by decide) hq_pos.ne', hM2, one_mul,
          hTstep n hp h3, h1n, map_mul, hT2]
        calc
          n * ((n + 1) * M q) = n * (2 * (q * M q)) := by
            rw [show n + 1 = 2 * q by omega]
            ring
          _ = n * (2 * T q) := by rw [ihq]
      · obtain ⟨d, hd_dvd, hd_ge2, hd_lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hdiv_lt : n / d < n := Nat.div_lt_self hn (by omega)
        have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (by omega)
        have ih1 := ih d hd_lt (by omega)
        have ih2 := ih (n / d) hdiv_lt hdiv_pos
        calc
          n * M n = (d * (n / d)) * M (d * (n / d)) := by rw [hmul]
          _ = (d * M d) * ((n / d) * M (n / d)) := by
            rw [hMmul (by omega) hdiv_pos.ne']
            ring
          _ = T d * T (n / d) := by rw [ih1, ih2]
          _ = T n := by rw [← map_mul, hmul]
  refine ⟨F, G, hF2, hFdom, hFstep, hG2, hGpos, hGstep, ?_⟩
  intro n hn
  refine ⟨(T n).factorization 2, (D n).primeFactorsList, ?_, hF_apply hn.ne',
    fun r => hG_apply r hn.ne', ?_⟩
  · intro p hpL
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hpL
    have hdvd : p ∣ D n := Nat.dvd_of_mem_primeFactorsList hpL
    have hnot2 : ¬ 2 ∣ D n := Nat.not_dvd_ordCompl Nat.prime_two (hTnz n hn.ne')
    have hp_ne2 : p ≠ 2 := fun h2 => hnot2 (h2 ▸ hdvd)
    have hp2 : 2 ≤ p := hp.two_le
    exact ⟨hp, by omega⟩
  · change n * M n = 2 ^ (T n).factorization 2 * ((D n).primeFactorsList).prod
    rw [hexpand n hn, Nat.prod_primeFactorsList (hDnz hn.ne')]
    exact (Nat.ordProj_mul_ordCompl_eq_self (T n) 2).symm
