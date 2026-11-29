import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H1
-- Credit: @Carson1903

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux k a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModAux_eq : ∀ k a e m : ℕ, e < 2 ^ k → powModAux k a e m = a ^ e % m
  | 0, a, e, m, h => by
    have he : e = 0 := by omega
    subst he; simp [powModAux]
  | k + 1, a, e, m, h => by
    simp only [powModAux]
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      rw [powModAux_eq k a (e / 2) m hlt, ← Nat.mul_mod, ← pow_add, ← two_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)]
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      have hodd : 2 * (e / 2) + 1 = e := by omega
      rw [powModAux_eq k a (e / 2) m hlt]
      calc (a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * a) % m
          = (a ^ (e / 2) * a ^ (e / 2) % m * a) % m := by rw [← Nat.mul_mod]
        _ = (a ^ (e / 2) * a ^ (e / 2) * a) % m := Nat.mod_mul_mod _ _ _
        _ = a ^ e % m := by rw [← pow_add, ← two_mul, ← pow_succ, hodd]

private def powMod (a e m : ℕ) : ℕ := powModAux 25 a e m

private lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 25) : powMod a e m = a ^ e % m :=
  powModAux_eq 25 a e m he

private lemma dvd_two_pow_add_one {a e0 p : ℕ} (he0 : e0 < 2 ^ 25) (hmod : a % (2 * e0) = e0)
    (hp : (powMod 2 e0 p + 1) % p = 0) : p ∣ 2 ^ a + 1 := by
  have h1 : 1 + 2 ^ e0 ∣ 1 + 2 ^ a :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul hmod
  have h2 : p ∣ 1 + 2 ^ e0 := by
    rw [add_comm, Nat.dvd_iff_mod_eq_zero]
    rw [powMod_eq he0] at hp
    simpa [Nat.add_mod] using hp
  simpa [add_comm] using h2.trans h1

private lemma zmod_pow_eq_of_powMod {p a e r : ℕ} (he : e < 2 ^ 25) (h : powMod a e p = r) :
    ((a : ZMod p) ^ e) = (r : ZMod p) := by
  rw [powMod_eq he] at h
  have h1 : ((a ^ e % p : ℕ) : ZMod p) = (r : ZMod p) := congrArg (Nat.cast : ℕ → ZMod p) h
  rw [ZMod.natCast_mod] at h1
  simpa using h1

private lemma prime_of_lucas {p g : ℕ} (hp2 : 2 ≤ p) (hplt : p < 2 ^ 25) (hs : List ℕ)
    (hprod : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ hs)
    (h1 : powMod g (p - 1) p = 1)
    (h2 : ∀ q ∈ hs, powMod g ((p - 1) / q) p ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · simpa using zmod_pow_eq_of_powMod (by omega) h1
  · intro q hq hqd
    have hmem := hprod q hq hqd
    have hne := h2 q hmem
    intro heq
    apply hne
    have hlt_exp : (p - 1) / q < 2 ^ 25 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hcast : ((powMod g ((p - 1) / q) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← zmod_pow_eq_of_powMod hlt_exp rfl]
      simpa using heq
    have hlt : powMod g ((p - 1) / q) p < p := by
      rw [powMod_eq hlt_exp]
      exact Nat.mod_lt _ (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    exact hmod

private lemma dvd_mem_of_list_prod {hs : List ℕ} (hpr : ∀ q ∈ hs, q.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ hs.prod) : q ∈ hs := by
  induction hs with
  | nil =>
    simp at hd
    exact absurd hd hq.ne_one
  | cons x xs ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqx | hqxs
    · have hx : x.Prime := hpr x (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx
      simp [heq]
    · exact List.mem_cons_of_mem x (ih (fun r hr => hpr r (List.mem_cons_of_mem x hr)) hqxs)

private lemma dvd_mem_of_prod {n : ℕ} (hs : List ℕ) (hprod : n = hs.prod)
    (hpr : ∀ q ∈ hs, q.Prime) : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ hs := by
  intro q hq hd
  rw [hprod] at hd
  exact dvd_mem_of_list_prod hpr hq hd

private lemma prime_290497 : Nat.Prime 290497 := by
  refine prime_of_lucas (g := 5) (by decide) (by decide) [2, 2, 2, 2, 2, 2, 3, 17, 89] ?_ (by decide) (by decide)
  exact dvd_mem_of_prod _ (by decide) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private lemma prime_744721 : Nat.Prime 744721 := by
  refine prime_of_lucas (g := 33) (by decide) (by decide) [2, 2, 2, 2, 3, 5, 29, 107] ?_ (by decide) (by decide)
  exact dvd_mem_of_prod _ (by decide) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private lemma prime_1489441 : Nat.Prime 1489441 := by
  refine prime_of_lucas (g := 11) (by decide) (by decide) [2, 2, 2, 2, 2, 3, 5, 29, 107] ?_ (by decide) (by decide)
  exact dvd_mem_of_prod _ (by decide) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  refine ⟨0, fun n hn hs hk => False.elim ?_⟩
  have h3sq : (3 : ℕ) ^ 2 ∣ n := ((hs 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (by decide : (3 : ℕ) ∣ 3 ^ 2).trans h3sq
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hge2 : 2 ≤ n.factorization r := by omega
    have hsq : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2
    exact hr3 ((hs r).mp ⟨hrp, hr2, hsq⟩)
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set a := padicValNat 2 n
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, -, -, -, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  rcases hk with ⟨k, hkmem, hka⟩
  have ha16 : a % 16 = 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
    rcases hkmem with rfl | rfl | rfl | rfl <;> omega
  have h257 : 257 ∈ P := F2 257 (by norm_num) (by decide) (by simp)
    (dvd_two_pow_add_one (e0 := 8) (by decide) ha16 (by decide))
  have h43 : 43 ∈ P := F1 43 (by norm_num) (by decide) (by simp) 257 h257 (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl
  · have h4289 : 4289 ∈ P := F2 4289 (by norm_num) (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 536) (by decide) (by omega) (by decide))
    have heq := F3 11 (by norm_num) (by decide) (by simp) 43 h43 4289 h4289 (by decide) (by decide)
    omega
  · have h19777 : 19777 ∈ P := F2 19777 (by norm_num) (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 824) (by decide) (by omega) (by decide))
    have heq := F3 11 (by norm_num) (by decide) (by simp) 43 h43 19777 h19777 (by decide) (by decide)
    omega
  · have h1489441 : 1489441 ∈ P := F2 1489441 prime_1489441 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 856) (by decide) (by omega) (by decide))
    have h744721 : 744721 ∈ P := F1 744721 prime_744721 (by decide) (by simp) 1489441 h1489441 (by decide)
    have heq := F3 11 (by norm_num) (by decide) (by simp) 43 h43 744721 h744721 (by decide) (by decide)
    omega
  · have h290497 : 290497 ∈ P := F2 290497 prime_290497 (by decide) (by simp)
      (dvd_two_pow_add_one (e0 := 712) (by decide) (by omega) (by decide))
    have h11173 : 11173 ∈ P := F1 11173 (by norm_num) (by decide) (by simp) 290497 h290497 (by decide)
    have h37 : 37 ∈ P := F1 37 (by norm_num) (by decide) (by simp) 11173 h11173 (by decide)
    have h151 : 151 ∈ P := F1 151 (by norm_num) (by decide) (by simp) 11173 h11173 (by decide)
    have heq := F3 19 (by norm_num) (by decide) (by simp) 37 h37 151 h151 (by decide) (by decide)
    omega
