import OMAStatements.S_oeis_a385580
import Mathlib

namespace OMA.P_oeis_a385580

open OMA.S_oeis_a385580

private def SplitTriple (P Q1 Q2 : Multiset ℕ) : Prop :=
  ∃ a ∈ P, ∃ r : ℕ, 0 < r ∧ r < a ∧
    Q1 = (P.erase a).cons r ∧ Q2 = (P.erase a).cons (a - r)

private lemma step_card {M N : Multiset (Multiset ℕ)} (h : Step M N) :
    Multiset.card N = Multiset.card M + 1 := by
  obtain ⟨P, hP, a, _, r, _, _, rfl⟩ := h
  have h1 : Multiset.card (M.erase P) + 1 = Multiset.card M :=
    Multiset.card_erase_add_one hP
  simp
  omega

private lemma reflTransGen_step_card {M N : Multiset (Multiset ℕ)}
    (h : Relation.ReflTransGen Step M N) : Multiset.card M ≤ Multiset.card N := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rw [step_card hstep]
    omega

private lemma reflTransGen_step_eq_of_card_eq {M N : Multiset (Multiset ℕ)}
    (h : Relation.ReflTransGen Step M N) (hc : Multiset.card M = Multiset.card N) : M = N := by
  cases h with
  | refl => rfl
  | tail h1 hstep =>
    have hle := reflTransGen_step_card h1
    have hsc := step_card hstep
    omega

private lemma three_steps_of_card_four {M0 M3 : Multiset (Multiset ℕ)}
    (h : Relation.ReflTransGen Step M0 M3) (h0 : Multiset.card M0 = 1) (h3 : Multiset.card M3 = 4) :
    ∃ M1 M2, Step M0 M1 ∧ Step M1 M2 ∧ Step M2 M3 := by
  cases h with
  | refl => omega
  | tail h02 h23 =>
    rename_i M2
    have hc2 : Multiset.card M2 = 3 := by have := step_card h23; omega
    cases h02 with
    | refl => omega
    | tail h01 h12 =>
      rename_i M1
      have hc1 : Multiset.card M1 = 2 := by have := step_card h12; omega
      cases h01 with
      | refl => omega
      | tail h00 h01' =>
        rename_i M0'
        have hc0 : Multiset.card M0' = 1 := by have := step_card h01'; omega
        have heq := reflTransGen_step_eq_of_card_eq h00 (by omega)
        subst heq
        exact ⟨M1, M2, h01', h12, h23⟩

private lemma mset3_swap23 {α : Type*} (a b c : α) :
    ({a, b, c} : Multiset α) = {a, c, b} := by
  change a ::ₘ b ::ₘ c ::ₘ 0 = a ::ₘ c ::ₘ b ::ₘ 0
  rw [Multiset.cons_swap c b]

private lemma mset3_swap12 {α : Type*} (a b c : α) :
    ({a, b, c} : Multiset α) = {b, a, c} := by
  change a ::ₘ b ::ₘ c ::ₘ 0 = b ::ₘ a ::ₘ c ::ₘ 0
  rw [Multiset.cons_swap b a]

private lemma mset3_rot {α : Type*} (a b c : α) :
    ({a, b, c} : Multiset α) = {c, a, b} := by
  rw [mset3_swap23, mset3_swap12]

private lemma mset4_swap_pairs {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α) = {c, d, a, b} := by
  change a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 = c ::ₘ d ::ₘ a ::ₘ b ::ₘ 0
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c, Multiset.cons_swap b d, Multiset.cons_swap a d]

private lemma mset_add_pair_singleton {α : Type*} (a b c : α) :
    ({c} : Multiset α) + {a, b} = {a, b, c} := by
  change (c ::ₘ 0) + (a ::ₘ b ::ₘ 0) = a ::ₘ b ::ₘ c ::ₘ 0
  simp only [Multiset.cons_add, Multiset.zero_add]
  exact (mset3_rot a b c).symm

private lemma mset_add_pair_pair {α : Type*} (a b c d : α) :
    ({c, d} : Multiset α) + {a, b} = {a, b, c, d} := by
  change (c ::ₘ d ::ₘ 0) + (a ::ₘ b ::ₘ 0) = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0
  simp only [Multiset.cons_add, Multiset.zero_add]
  exact mset4_swap_pairs c d a b

private lemma splitTriple_of_triple {x y z : ℕ} {Q1 Q2 : Multiset ℕ}
    (h : SplitTriple ({x, y, z} : Multiset ℕ) Q1 Q2) :
    (∃ r, 0 < r ∧ r < x ∧ Q1 = {r, y, z} ∧ Q2 = {x - r, y, z}) ∨
    (∃ r, 0 < r ∧ r < y ∧ Q1 = {x, r, z} ∧ Q2 = {x, y - r, z}) ∨
    (∃ r, 0 < r ∧ r < z ∧ Q1 = {x, y, r} ∧ Q2 = {x, y, z - r}) := by
  obtain ⟨a, ha, r, hr0, hra, hQ1, hQ2⟩ := h
  have hmem : a = x ∨ a = y ∨ a = z := by simpa using ha
  rcases hmem with rfl | rfl | rfl
  · left
    refine ⟨r, hr0, hra, ?_, ?_⟩
    · rw [hQ1]; simp
    · rw [hQ2]; simp
  · right; left
    have her : ({x, a, z} : Multiset ℕ).erase a = {x, z} := by
      rw [mset3_swap12 x a z]; simp
    refine ⟨r, hr0, hra, ?_, ?_⟩
    · rw [hQ1, her]; exact mset3_swap12 r x z
    · rw [hQ2, her]; exact mset3_swap12 (a - r) x z
  · right; right
    have her : ({x, y, a} : Multiset ℕ).erase a = {x, y} := by
      rw [mset3_rot x y a]; simp
    refine ⟨r, hr0, hra, ?_, ?_⟩
    · rw [hQ1, her]; exact (mset3_rot x y r).symm
    · rw [hQ2, her]; exact (mset3_rot x y (a - r)).symm

private lemma step_singleton {P : Multiset ℕ} {N : Multiset (Multiset ℕ)}
    (h : Step {P} N) : ∃ Q1 Q2, SplitTriple P Q1 Q2 ∧ N = {Q1, Q2} := by
  obtain ⟨P', hP', a, ha, r, hr0, hra, rfl⟩ := h
  obtain rfl : P' = P := by simpa using hP'
  refine ⟨(P'.erase a).cons r, (P'.erase a).cons (a - r), ⟨a, ha, r, hr0, hra, rfl, rfl⟩, ?_⟩
  simp

private lemma step_pair {P1 P2 : Multiset ℕ} {N : Multiset (Multiset ℕ)}
    (h : Step {P1, P2} N) :
    (∃ Q1 Q2, SplitTriple P1 Q1 Q2 ∧ N = {Q1, Q2, P2}) ∨
    (∃ Q1 Q2, SplitTriple P2 Q1 Q2 ∧ N = {Q1, Q2, P1}) := by
  obtain ⟨P, hP, a, ha, r, hr0, hra, rfl⟩ := h
  have hmem : P = P1 ∨ P = P2 := by simpa using hP
  rcases hmem with rfl | rfl
  · left
    refine ⟨(P.erase a).cons r, (P.erase a).cons (a - r), ⟨a, ha, r, hr0, hra, rfl, rfl⟩, ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head]
    exact mset_add_pair_singleton _ _ _
  · right
    refine ⟨(P.erase a).cons r, (P.erase a).cons (a - r), ⟨a, ha, r, hr0, hra, rfl, rfl⟩, ?_⟩
    have her : ({P1, P} : Multiset (Multiset ℕ)).erase P = {P1} := by
      rw [Multiset.pair_comm]; simp
    rw [her]
    exact mset_add_pair_singleton _ _ _

private lemma step_triple_mset {P1 P2 P3 : Multiset ℕ} {N : Multiset (Multiset ℕ)}
    (h : Step {P1, P2, P3} N) :
    (∃ Q1 Q2, SplitTriple P1 Q1 Q2 ∧ N = {Q1, Q2, P2, P3}) ∨
    (∃ Q1 Q2, SplitTriple P2 Q1 Q2 ∧ N = {Q1, Q2, P1, P3}) ∨
    (∃ Q1 Q2, SplitTriple P3 Q1 Q2 ∧ N = {Q1, Q2, P1, P2}) := by
  obtain ⟨P, hP, a, ha, r, hr0, hra, rfl⟩ := h
  have hmem : P = P1 ∨ P = P2 ∨ P = P3 := by simpa using hP
  rcases hmem with rfl | rfl | rfl
  · left
    refine ⟨(P.erase a).cons r, (P.erase a).cons (a - r), ⟨a, ha, r, hr0, hra, rfl, rfl⟩, ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head]
    exact mset_add_pair_pair _ _ _ _
  · right; left
    refine ⟨(P.erase a).cons r, (P.erase a).cons (a - r), ⟨a, ha, r, hr0, hra, rfl, rfl⟩, ?_⟩
    have her : ({P1, P, P3} : Multiset (Multiset ℕ)).erase P = {P1, P3} := by
      rw [mset3_swap12 P1 P P3]; simp
    rw [her]
    exact mset_add_pair_pair _ _ _ _
  · right; right
    refine ⟨(P.erase a).cons r, (P.erase a).cons (a - r), ⟨a, ha, r, hr0, hra, rfl, rfl⟩, ?_⟩
    have her : ({P1, P2, P} : Multiset (Multiset ℕ)).erase P = {P1, P2} := by
      rw [mset3_rot P1 P2 P]; simp
    rw [her]
    exact mset_add_pair_pair _ _ _ _

private lemma triple_prod (x y z : ℕ) : ({x, y, z} : Multiset ℕ).prod = x * y * z := by
  simp [mul_assoc]

private lemma not_prime_dvd_of_pos_lt {p x : ℕ} (hx0 : 0 < x) (hxp : x < p) : ¬ p ∣ x := by
  intro hd
  have := Nat.le_of_dvd hx0 hd
  omega

private lemma not_prime_dvd_mul_lt {p x y : ℕ} (hp : p.Prime)
    (hx0 : 0 < x) (hxp : x < p) (hy0 : 0 < y) (hyp : y < p) : ¬ p ∣ x * y := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact not_prime_dvd_of_pos_lt hx0 hxp h1
  · exact not_prime_dvd_of_pos_lt hy0 hyp h2

private lemma not_prod_eq_p2 {p x y u : ℕ} (hp : p.Prime)
    (hx0 : 0 < x) (hxp : x < p) (hy0 : 0 < y) (hyp : y < p) :
    x * y * p ≠ u * p * p := by
  intro h
  have hp0 : 0 < p := hp.pos
  have h1 : x * y = u * p := by nlinarith
  exact not_prime_dvd_mul_lt hp hx0 hxp hy0 hyp ⟨u, by linarith⟩

private lemma not_prod_eq_p1 {p x y z u v : ℕ} (hp : p.Prime)
    (hx0 : 0 < x) (hxp : x < p) (hy0 : 0 < y) (hyp : y < p) (hz0 : 0 < z) (hzp : z < p) :
    x * y * z ≠ u * v * p := by
  intro h
  have hd : p ∣ (x * y) * z := ⟨u * v, by linarith⟩
  rcases hp.dvd_mul.mp hd with hxy | hz
  · exact not_prime_dvd_mul_lt hp hx0 hxp hy0 hyp hxy
  · exact not_prime_dvd_of_pos_lt hz0 hzp hz

private lemma case_ab_pa_c {p a u v : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hap : a < p) (hu0 : 0 < u) (hup : u < p) (hv0 : 0 < v) (hvp : v < p)
    (h : a * u * p = (p - a) * v * p) : ({a, u, p} : Multiset ℕ) = {p - a, v, p} := by
  have hp0 : 0 < p := hp.pos
  have h1 : a * u = (p - a) * v := by nlinarith
  have h2 : a * (u + v) = p * v := by
    have hsub : (p - a) * v + a * v = p * v := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hap.le]
    linarith
  have hd : p ∣ a * (u + v) := ⟨v, h2⟩
  have hduv : p ∣ u + v := (hp.dvd_mul.mp hd).resolve_left (not_prime_dvd_of_pos_lt ha0 hap)
  obtain ⟨k, hk⟩ := hduv
  have hk1 : k = 1 := by
    have : 0 < u + v := by omega
    have : u + v < 2 * p := by omega
    nlinarith
  have huv : u + v = p := by rw [hk, hk1, mul_one]
  have hva : v = a := by nlinarith
  have hup_a : u = p - a := by omega
  subst hva hup_a
  exact mset3_swap12 v (p - v) p

private lemma case_cb_apb {p a b c : ℕ} (hp : p.Prime)
    (hc0 : 0 < c) (hca : c < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p)
    (h : c * b * p = a * (p - b) * p) : ({c, b, p} : Multiset ℕ) = {a, p - b, p} := by
  have hp0 : 0 < p := hp.pos
  have h1 : c * b = a * (p - b) := by nlinarith
  have h2 : (a + c) * b = a * p := by
    have hsub : a * (p - b) + a * b = a * p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hbp.le]
    linarith
  have hd : p ∣ (a + c) * b := ⟨a, by linarith⟩
  have hdac : p ∣ a + c := (hp.dvd_mul.mp hd).resolve_right (not_prime_dvd_of_pos_lt hb0 hbp)
  obtain ⟨k, hk⟩ := hdac
  have hk1 : k = 1 := by
    have : 0 < a + c := by omega
    have : a + c < 2 * p := by omega
    nlinarith
  have hac : a + c = p := by rw [hk, hk1, mul_one]
  have hba : b = a := by nlinarith
  have hc_eq : c = p - b := by omega
  subst hba hc_eq
  exact mset3_swap12 (p - b) b p

private lemma mul_cancel_first {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : x * a * b = y * a * b) : x = y :=
  Nat.eq_of_mul_eq_mul_right ha (Nat.eq_of_mul_eq_mul_right hb h)

private lemma mul_cancel_mid {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a * x * b = a * y * b) : x = y :=
  Nat.eq_of_mul_eq_mul_left ha (Nat.eq_of_mul_eq_mul_right hb h)

private lemma mul_cancel_last {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a * b * x = a * b * y) : x = y :=
  Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb) h

private lemma inj_four_p2 {p x y z w : ℕ} (hp : p.Prime) :
    ∀ P ∈ ({({x, p, p} : Multiset ℕ), {y, p, p}, {z, p, p}, {w, p, p}} : Multiset (Multiset ℕ)),
    ∀ Q ∈ ({({x, p, p} : Multiset ℕ), {y, p, p}, {z, p, p}, {w, p, p}} : Multiset (Multiset ℕ)),
      P.prod = Q.prod → P = Q := by
  have hp0 : 0 < p := hp.pos
  intro P hP Q hQ hprod
  have hP' : P = {x, p, p} ∨ P = {y, p, p} ∨ P = {z, p, p} ∨ P = {w, p, p} := by simpa using hP
  have hQ' : Q = {x, p, p} ∨ Q = {y, p, p} ∨ Q = {z, p, p} ∨ Q = {w, p, p} := by simpa using hQ
  rcases hP' with rfl | rfl | rfl | rfl <;> rcases hQ' with rfl | rfl | rfl | rfl <;>
    simp only [triple_prod] at hprod <;>
    (try rfl) <;>
    exact congrArg (fun t => ({t, p, p} : Multiset ℕ)) (mul_cancel_first hp0 hp0 hprod)

private lemma inj_two_p1_two_p2 {p u x y v w : ℕ} (hp : p.Prime)
    (hu0 : 0 < u) (hup : u < p) (hx0 : 0 < x) (hxp : x < p) (hy0 : 0 < y) (hyp : y < p) :
    ∀ P ∈ ({({u, x, p} : Multiset ℕ), {u, y, p}, {v, p, p}, {w, p, p}} : Multiset (Multiset ℕ)),
    ∀ Q ∈ ({({u, x, p} : Multiset ℕ), {u, y, p}, {v, p, p}, {w, p, p}} : Multiset (Multiset ℕ)),
      P.prod = Q.prod → P = Q := by
  have hp0 : 0 < p := hp.pos
  intro P hP Q hQ hprod
  have hP' : P = {u, x, p} ∨ P = {u, y, p} ∨ P = {v, p, p} ∨ P = {w, p, p} := by simpa using hP
  have hQ' : Q = {u, x, p} ∨ Q = {u, y, p} ∨ Q = {v, p, p} ∨ Q = {w, p, p} := by simpa using hQ
  rcases hP' with rfl | rfl | rfl | rfl <;> rcases hQ' with rfl | rfl | rfl | rfl <;>
    simp only [triple_prod] at hprod
  · rfl
  · exact congrArg (fun t => ({u, t, p} : Multiset ℕ)) (mul_cancel_mid hu0 hp0 hprod)
  · exact (not_prod_eq_p2 hp hu0 hup hx0 hxp hprod).elim
  · exact (not_prod_eq_p2 hp hu0 hup hx0 hxp hprod).elim
  · exact congrArg (fun t => ({u, t, p} : Multiset ℕ)) (mul_cancel_mid hu0 hp0 hprod)
  · rfl
  · exact (not_prod_eq_p2 hp hu0 hup hy0 hyp hprod).elim
  · exact (not_prod_eq_p2 hp hu0 hup hy0 hyp hprod).elim
  · exact (not_prod_eq_p2 hp hu0 hup hx0 hxp hprod.symm).elim
  · exact (not_prod_eq_p2 hp hu0 hup hy0 hyp hprod.symm).elim
  · rfl
  · exact congrArg (fun t => ({t, p, p} : Multiset ℕ)) (mul_cancel_first hp0 hp0 hprod)
  · exact (not_prod_eq_p2 hp hu0 hup hx0 hxp hprod.symm).elim
  · exact (not_prod_eq_p2 hp hu0 hup hy0 hyp hprod.symm).elim
  · exact congrArg (fun t => ({t, p, p} : Multiset ℕ)) (mul_cancel_first hp0 hp0 hprod)
  · rfl

private lemma inj_balanced_p1 {p a b c : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p) :
    ∀ P ∈ ({({a, b, p} : Multiset ℕ), {a, p - b, p}, {p - a, c, p}, {p - a, p - c, p}} : Multiset (Multiset ℕ)),
    ∀ Q ∈ ({({a, b, p} : Multiset ℕ), {a, p - b, p}, {p - a, c, p}, {p - a, p - c, p}} : Multiset (Multiset ℕ)),
      P.prod = Q.prod → P = Q := by
  have hp0 : 0 < p := hp.pos
  have hpa0 : 0 < p - a := by omega
  have hpb0 : 0 < p - b := by omega
  have hpbp : p - b < p := by omega
  have hpc0 : 0 < p - c := by omega
  have hpcp : p - c < p := by omega
  intro P hP Q hQ hprod
  have hP' : P = {a, b, p} ∨ P = {a, p - b, p} ∨ P = {p - a, c, p} ∨ P = {p - a, p - c, p} := by
    simpa using hP
  have hQ' : Q = {a, b, p} ∨ Q = {a, p - b, p} ∨ Q = {p - a, c, p} ∨ Q = {p - a, p - c, p} := by
    simpa using hQ
  rcases hP' with rfl | rfl | rfl | rfl <;> rcases hQ' with rfl | rfl | rfl | rfl <;>
    simp only [triple_prod] at hprod
  · rfl
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · exact case_ab_pa_c hp ha0 hap hb0 hbp hc0 hcp hprod
  · exact case_ab_pa_c hp ha0 hap hb0 hbp hpc0 hpcp hprod
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · rfl
  · exact case_ab_pa_c hp ha0 hap hpb0 hpbp hc0 hcp hprod
  · exact case_ab_pa_c hp ha0 hap hpb0 hpbp hpc0 hpcp hprod
  · exact (case_ab_pa_c hp ha0 hap hb0 hbp hc0 hcp hprod.symm).symm
  · exact (case_ab_pa_c hp ha0 hap hpb0 hpbp hc0 hcp hprod.symm).symm
  · rfl
  · exact congrArg (fun t => ({p - a, t, p} : Multiset ℕ)) (mul_cancel_mid hpa0 hp0 hprod)
  · exact (case_ab_pa_c hp ha0 hap hb0 hbp hpc0 hpcp hprod.symm).symm
  · exact (case_ab_pa_c hp ha0 hap hpb0 hpbp hpc0 hpcp hprod.symm).symm
  · exact congrArg (fun t => ({p - a, t, p} : Multiset ℕ)) (mul_cancel_mid hpa0 hp0 hprod)
  · rfl

private lemma inj_cut_a {p a b c : ℕ} (hp : p.Prime)
    (hc0 : 0 < c) (hca : c < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) :
    ∀ P ∈ ({({c, b, p} : Multiset ℕ), {a - c, b, p}, {a, p - b, p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
    ∀ Q ∈ ({({c, b, p} : Multiset ℕ), {a - c, b, p}, {a, p - b, p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
      P.prod = Q.prod → P = Q := by
  have hp0 : 0 < p := hp.pos
  have ha0 : 0 < a := by omega
  have hcp : c < p := by omega
  have hac0 : 0 < a - c := by omega
  have haca : a - c < a := by omega
  have hacp : a - c < p := by omega
  have hpb0 : 0 < p - b := by omega
  have hpbp : p - b < p := by omega
  intro P hP Q hQ hprod
  have hP' : P = {c, b, p} ∨ P = {a - c, b, p} ∨ P = {a, p - b, p} ∨ P = {p - a, p, p} := by
    simpa using hP
  have hQ' : Q = {c, b, p} ∨ Q = {a - c, b, p} ∨ Q = {a, p - b, p} ∨ Q = {p - a, p, p} := by
    simpa using hQ
  rcases hP' with rfl | rfl | rfl | rfl <;> rcases hQ' with rfl | rfl | rfl | rfl <;>
    simp only [triple_prod] at hprod
  · rfl
  · exact congrArg (fun t => ({t, b, p} : Multiset ℕ)) (mul_cancel_first hb0 hp0 hprod)
  · exact case_cb_apb hp hc0 hca hap hb0 hbp hprod
  · exact (not_prod_eq_p2 hp hc0 hcp hb0 hbp hprod).elim
  · exact congrArg (fun t => ({t, b, p} : Multiset ℕ)) (mul_cancel_first hb0 hp0 hprod)
  · rfl
  · exact case_cb_apb hp hac0 haca hap hb0 hbp hprod
  · exact (not_prod_eq_p2 hp hac0 hacp hb0 hbp hprod).elim
  · exact (case_cb_apb hp hc0 hca hap hb0 hbp hprod.symm).symm
  · exact (case_cb_apb hp hac0 haca hap hb0 hbp hprod.symm).symm
  · rfl
  · exact (not_prod_eq_p2 hp ha0 hap hpb0 hpbp hprod).elim
  · exact (not_prod_eq_p2 hp hc0 hcp hb0 hbp hprod.symm).elim
  · exact (not_prod_eq_p2 hp hac0 hacp hb0 hbp hprod.symm).elim
  · exact (not_prod_eq_p2 hp ha0 hap hpb0 hpbp hprod.symm).elim
  · rfl

private lemma inj_cut_b {p a b c : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hap : a < p) (hc0 : 0 < c) (hcb : c < b) (hbp : b < p) :
    ∀ P ∈ ({({a, c, p} : Multiset ℕ), {a, b - c, p}, {a, p - b, p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
    ∀ Q ∈ ({({a, c, p} : Multiset ℕ), {a, b - c, p}, {a, p - b, p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
      P.prod = Q.prod → P = Q := by
  have hp0 : 0 < p := hp.pos
  have hcp : c < p := by omega
  have hbc0 : 0 < b - c := by omega
  have hbcp : b - c < p := by omega
  have hpb0 : 0 < p - b := by omega
  have hpbp : p - b < p := by omega
  intro P hP Q hQ hprod
  have hP' : P = {a, c, p} ∨ P = {a, b - c, p} ∨ P = {a, p - b, p} ∨ P = {p - a, p, p} := by
    simpa using hP
  have hQ' : Q = {a, c, p} ∨ Q = {a, b - c, p} ∨ Q = {a, p - b, p} ∨ Q = {p - a, p, p} := by
    simpa using hQ
  rcases hP' with rfl | rfl | rfl | rfl <;> rcases hQ' with rfl | rfl | rfl | rfl <;>
    simp only [triple_prod] at hprod
  · rfl
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · exact (not_prod_eq_p2 hp ha0 hap hc0 hcp hprod).elim
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · rfl
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · exact (not_prod_eq_p2 hp ha0 hap hbc0 hbcp hprod).elim
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · exact congrArg (fun t => ({a, t, p} : Multiset ℕ)) (mul_cancel_mid ha0 hp0 hprod)
  · rfl
  · exact (not_prod_eq_p2 hp ha0 hap hpb0 hpbp hprod).elim
  · exact (not_prod_eq_p2 hp ha0 hap hc0 hcp hprod.symm).elim
  · exact (not_prod_eq_p2 hp ha0 hap hbc0 hbcp hprod.symm).elim
  · exact (not_prod_eq_p2 hp ha0 hap hpb0 hpbp hprod.symm).elim
  · rfl

private lemma inj_cut_p {p a b c : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p) :
    ∀ P ∈ ({({a, b, c} : Multiset ℕ), {a, b, p - c}, {a, p - b, p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
    ∀ Q ∈ ({({a, b, c} : Multiset ℕ), {a, b, p - c}, {a, p - b, p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
      P.prod = Q.prod → P = Q := by
  have hp0 : 0 < p := hp.pos
  have hpb0 : 0 < p - b := by omega
  have hpbp : p - b < p := by omega
  have hpc0 : 0 < p - c := by omega
  have hpcp : p - c < p := by omega
  intro P hP Q hQ hprod
  have hP' : P = {a, b, c} ∨ P = {a, b, p - c} ∨ P = {a, p - b, p} ∨ P = {p - a, p, p} := by
    simpa using hP
  have hQ' : Q = {a, b, c} ∨ Q = {a, b, p - c} ∨ Q = {a, p - b, p} ∨ Q = {p - a, p, p} := by
    simpa using hQ
  rcases hP' with rfl | rfl | rfl | rfl <;> rcases hQ' with rfl | rfl | rfl | rfl <;>
    simp only [triple_prod] at hprod
  · rfl
  · exact congrArg (fun t => ({a, b, t} : Multiset ℕ)) (mul_cancel_last ha0 hb0 hprod)
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hc0 hcp hprod).elim
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hc0 hcp hprod).elim
  · exact congrArg (fun t => ({a, b, t} : Multiset ℕ)) (mul_cancel_last ha0 hb0 hprod)
  · rfl
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hpc0 hpcp hprod).elim
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hpc0 hpcp hprod).elim
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hc0 hcp hprod.symm).elim
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hpc0 hpcp hprod.symm).elim
  · rfl
  · exact (not_prod_eq_p2 hp ha0 hap hpb0 hpbp hprod).elim
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hc0 hcp hprod.symm).elim
  · exact (not_prod_eq_p1 hp ha0 hap hb0 hbp hpc0 hpcp hprod.symm).elim
  · exact (not_prod_eq_p2 hp ha0 hap hpb0 hpbp hprod.symm).elim
  · rfl

private lemma step3_from_type1 {p u v w : ℕ} (hp : p.Prime)
    (hu0 : 0 < u) (hup : u < p) (hv0 : 0 < v) (hvp : v < p) (hw0 : 0 < w) (hwp : w < p)
    {M3 : Multiset (Multiset ℕ)} (h : Step {{u, p, p}, {v, p, p}, {w, p, p}} M3) :
    ∀ P ∈ M3, ∀ Q ∈ M3, P.prod = Q.prod → P = Q := by
  have handle : ∀ {x y z : ℕ} {Q1 Q2 : Multiset ℕ},
      0 < x → x < p → SplitTriple {x, p, p} Q1 Q2 →
      ∀ P ∈ ({Q1, Q2, {y, p, p}, {z, p, p}} : Multiset (Multiset ℕ)),
      ∀ Q ∈ ({Q1, Q2, {y, p, p}, {z, p, p}} : Multiset (Multiset ℕ)),
        P.prod = Q.prod → P = Q := by
    intro x y z Q1 Q2 hx0 hxp hsp
    rcases splitTriple_of_triple hsp with ⟨r, hr0, hrx, rfl, rfl⟩ | ⟨r, hr0, hrp, rfl, rfl⟩ | ⟨r, hr0, hrp, rfl, rfl⟩
    · exact inj_four_p2 hp
    · exact inj_two_p1_two_p2 hp hx0 hxp hr0 hrp (by omega) (by omega)
    · rw [mset3_swap23 x p r, mset3_swap23 x p (p - r)]
      exact inj_two_p1_two_p2 hp hx0 hxp hr0 hrp (by omega) (by omega)
  rcases step_triple_mset h with ⟨Q1, Q2, hsp, rfl⟩ | ⟨Q1, Q2, hsp, rfl⟩ | ⟨Q1, Q2, hsp, rfl⟩
  · exact handle hu0 hup hsp
  · exact handle hv0 hvp hsp
  · exact handle hw0 hwp hsp

private lemma step3_from_type2 {p a b : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p)
    {M3 : Multiset (Multiset ℕ)} (h : Step {{a, b, p}, {a, p - b, p}, {p - a, p, p}} M3) :
    ∀ P ∈ M3, ∀ Q ∈ M3, P.prod = Q.prod → P = Q := by
  have handle_ab : ∀ {b' : ℕ} {Q1 Q2 : Multiset ℕ},
      0 < b' → b' < p → SplitTriple {a, b', p} Q1 Q2 →
      ∀ P ∈ ({Q1, Q2, {a, p - b', p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
      ∀ Q ∈ ({Q1, Q2, {a, p - b', p}, {p - a, p, p}} : Multiset (Multiset ℕ)),
        P.prod = Q.prod → P = Q := by
    intro b' Q1 Q2 hb'0 hb'p hsp
    rcases splitTriple_of_triple hsp with ⟨c, hc0, hca, rfl, rfl⟩ | ⟨c, hc0, hcb, rfl, rfl⟩ | ⟨c, hc0, hcp, rfl, rfl⟩
    · exact inj_cut_a hp hc0 hca hap hb'0 hb'p
    · exact inj_cut_b hp ha0 hap hc0 hcb hb'p
    · exact inj_cut_p hp ha0 hap hb'0 hb'p hc0 hcp
  rcases step_triple_mset h with ⟨Q1, Q2, hsp, rfl⟩ | ⟨Q1, Q2, hsp, rfl⟩ | ⟨Q1, Q2, hsp, rfl⟩
  · exact handle_ab hb0 hbp hsp
  · have hsub : p - (p - b) = b := Nat.sub_sub_self hbp.le
    rw [← hsub]
    exact handle_ab (b' := p - b) (by omega) (by omega) hsp
  · rcases splitTriple_of_triple hsp with ⟨c, hc0, hca, rfl, rfl⟩ | ⟨c, hc0, hcp, rfl, rfl⟩ | ⟨c, hc0, hcp, rfl, rfl⟩
    · rw [mset4_swap_pairs ({c, p, p} : Multiset ℕ) {p - a - c, p, p} {a, b, p} {a, p - b, p}]
      exact inj_two_p1_two_p2 hp ha0 hap hb0 hbp (by omega) (by omega)
    · rw [mset4_swap_pairs ({p - a, c, p} : Multiset ℕ) {p - a, p - c, p} {a, b, p} {a, p - b, p}]
      exact inj_balanced_p1 hp ha0 hap hb0 hbp hc0 hcp
    · rw [mset3_swap23 (p - a) p c, mset3_swap23 (p - a) p (p - c)]
      rw [mset4_swap_pairs ({p - a, c, p} : Multiset ℕ) {p - a, p - c, p} {a, b, p} {a, p - b, p}]
      exact inj_balanced_p1 hp ha0 hap hb0 hbp hc0 hcp

private lemma step2_from_pair {p a : ℕ} (hp : p.Prime) (ha0 : 0 < a) (hap : a < p)
    {M2 M3 : Multiset (Multiset ℕ)}
    (h12 : Step {{a, p, p}, {p - a, p, p}} M2) (h23 : Step M2 M3) :
    ∀ P ∈ M3, ∀ Q ∈ M3, P.prod = Q.prod → P = Q := by
  have handle : ∀ {x : ℕ} {Q1 Q2 : Multiset ℕ},
      0 < x → x < p → SplitTriple {x, p, p} Q1 Q2 →
      Step {Q1, Q2, {p - x, p, p}} M3 →
      ∀ P ∈ M3, ∀ Q ∈ M3, P.prod = Q.prod → P = Q := by
    intro x Q1 Q2 hx0 hxp hsp hstep
    rcases splitTriple_of_triple hsp with ⟨b, hb0, hbx, rfl, rfl⟩ | ⟨b, hb0, hbp, rfl, rfl⟩ | ⟨b, hb0, hbp, rfl, rfl⟩
    · exact step3_from_type1 hp hb0 (by omega) (by omega) (by omega) (by omega) (by omega) hstep
    · exact step3_from_type2 hp hx0 hxp hb0 hbp hstep
    · rw [mset3_swap23 x p b, mset3_swap23 x p (p - b)] at hstep
      exact step3_from_type2 hp hx0 hxp hb0 hbp hstep
  rcases step_pair h12 with ⟨Q1, Q2, hsp, rfl⟩ | ⟨Q1, Q2, hsp, rfl⟩
  · exact handle ha0 hap hsp h23
  · have hsub : p - (p - a) = a := Nat.sub_sub_self hap.le
    rw [← hsub] at h23
    exact handle (x := p - a) (by omega) (by omega) hsp h23

private lemma prod_inj_of_ways {p : ℕ} (hp : p.Prime) {S : Finset (Multiset ℕ)} (hS : S ∈ Ways p) :
    Set.InjOn (fun P : Multiset ℕ => P.prod) (S : Set (Multiset ℕ)) := by
  obtain ⟨hcard, hreach⟩ := hS
  have hc0 : Multiset.card ({{p, p, p}} : Multiset (Multiset ℕ)) = 1 := rfl
  have hc3 : Multiset.card S.val = 4 := hcard
  obtain ⟨M1, M2, h01, h12, h23⟩ := three_steps_of_card_four hreach hc0 hc3
  obtain ⟨Q1, Q2, hsp, rfl⟩ := step_singleton h01
  have hall : ∀ P ∈ S.val, ∀ Q ∈ S.val, P.prod = Q.prod → P = Q := by
    rcases splitTriple_of_triple hsp with ⟨a, ha0, hap, rfl, rfl⟩ | ⟨a, ha0, hap, rfl, rfl⟩ | ⟨a, ha0, hap, rfl, rfl⟩
    · exact step2_from_pair hp ha0 hap h12 h23
    · rw [mset3_swap12 p a p, mset3_swap12 p (p - a) p] at h12
      exact step2_from_pair hp ha0 hap h12 h23
    · rw [mset3_rot p p a, mset3_rot p p (p - a)] at h12
      exact step2_from_pair hp ha0 hap h12 h23
  intro P hP Q hQ hprod
  exact hall P hP Q hQ hprod

end OMA.P_oeis_a385580

theorem OMA.solution : type_of% @OMA.S_oeis_a385580.main := by
  intro p hp
  unfold OMA.S_oeis_a385580.A385580 OMA.S_oeis_a385580.A384311
  congr 1
  ext S
  simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
  exact OMA.P_oeis_a385580.prod_inj_of_ways hp
