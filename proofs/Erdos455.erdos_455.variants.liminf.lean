import FormalConjectures.ErdosProblems.«455»

namespace OMA455

private def g (q : ℕ → ℕ) (i : ℕ) : ℕ := q (i + 1) - q i
private def S (q : ℕ → ℕ) (n d : ℕ) : Finset ℕ := (Finset.range n).filter (g q · = d)

private lemma q_succ {q : ℕ → ℕ} (hq : StrictMono q) (i : ℕ) : q (i + 1) = q i + g q i := by
  have := hq (show i < i + 1 by omega); unfold g; omega

private lemma q_ap {q : ℕ → ℕ} (hq : StrictMono q) (i d : ℕ) :
    ∀ k, (∀ j < k, g q (i + j) = d) → q (i + k) = q i + k * d := fun k => by
  induction k with
  | zero => intro _; simp
  | succ k ih => intro h; rw [← add_assoc, q_succ hq, ih fun j hj => h j (by omega), h k (by omega)]; ring

private lemma run_long {q : ℕ → ℕ} (hg : Monotone (g q)) (n d k : ℕ) (hk : k ≤ (S q n d).card)
    (hne : (S q n d).Nonempty) : ∀ j < k, g q ((S q n d).min' hne + j) = d := fun j hj => by
  set s := (S q n d).min' hne; set t := (S q n d).max' hne
  have hcard := Finset.card_le_card (show S q n d ⊆ Finset.Icc s t from fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩)
  simp only [Nat.card_Icc] at hcard
  have hgs : g q s = d := (Finset.mem_filter.mp (Finset.min'_mem (S q n d) hne)).2
  have hgt : g q t = d := (Finset.mem_filter.mp (Finset.max'_mem (S q n d) hne)).2
  exact le_antisymm (hgt ▸ hg (by omega)) (hgs ▸ hg (by omega))

private lemma run_bound {q : ℕ → ℕ} (hq : StrictMono q) (hp : ∀ n, (q n).Prime) (hg : Monotone (g q))
    (n d p : ℕ) (hd : 1 ≤ d) (pp : p.Prime) (hpd : ¬p ∣ d) (hpd1 : p ≤ d + 1) : (S q n d).card ≤ p - 1 := by
  by_contra hc; push Not at hc
  have hne : (S q n d).Nonempty := Finset.card_pos.mp (by omega)
  set s := (S q n d).min' hne
  have hrun := run_long hg n d p (by omega) hne
  have hap (k : ℕ) (hk : k ≤ p) : q (s + k) = q s + k * d := q_ap hq s d k fun j hj => hrun j (by omega)
  have := Fact.mk pp
  have hdz : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set k0 := ((-(q s : ZMod p)) / (d : ZMod p)).val
  have hk0lt : k0 < p := ZMod.val_lt _
  have hdiv : p ∣ q s + k0 * d := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; dsimp [k0]; rw [ZMod.natCast_zmod_val]; field_simp; ring
  have := (hp s).two_le
  rcases Nat.eq_zero_or_pos k0 with h0 | h0
  · rw [h0] at hdiv; simp at hdiv
    have hqs : q s = p := ((Nat.prime_dvd_prime_iff_eq pp (hp s)).mp hdiv).symm
    have hpr := hp (s + p)
    rw [hap p le_rfl, hqs, show p + p * d = p * (1 + d) by ring] at hpr
    rcases Nat.prime_mul_iff.mp hpr with ⟨_, h⟩ | ⟨_, h⟩ <;> [omega; exact pp.ne_one h]
  · have hpr := hp (s + k0); rw [hap k0 hk0lt.le] at hpr
    have := (Nat.prime_dvd_prime_iff_eq pp hpr).mp hdiv
    have := Nat.le_mul_of_pos_left d h0; omega

private lemma tail (D : ℕ) : ∑ m ∈ Finset.Icc 5 D, (1 : ℝ) / primorial m ≤ 3 / 20 := by
  have pdbl (n : ℕ) (hn : n ≠ 0) : primorial n * (n + 1) ≤ primorial (2 * n) := by
    obtain ⟨r, hr, hnr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
    rw [two_mul, primorial_add]
    exact Nat.mul_le_mul_left _ ((Nat.succ_le_of_lt hnr).trans (Finset.single_le_prod' (f := id)
      (fun _ hp => (Finset.mem_filter.mp hp).2.one_lt.le) (by simp; exact ⟨⟨by omega, by omega⟩, hr⟩)))
  have p5 : primorial 5 = 30 := by decide
  have p7 : primorial 7 = 210 := by decide
  let bnd (m : ℕ) : ℝ := if m ≤ 6 then 1 / 30 else if m ≤ 19 then 1 / 210 else (1 / 3) * (1 / ((m : ℝ) - 1) - 1 / m)
  have hinv (m : ℕ) (hm : 5 ≤ m) : (1 : ℝ) / primorial m ≤ bnd m := by
    dsimp [bnd]; split_ifs with h6 h19
    · have : (30 : ℝ) ≤ primorial m := by exact_mod_cast p5 ▸ primorial_mono hm
      gcongr
    · have : (210 : ℝ) ≤ primorial m := by exact_mod_cast p7 ▸ primorial_mono (show 7 ≤ m by omega)
      gcongr
    · have hpsq : 3 * m ^ 2 ≤ primorial m := by
        set n1 := m / 2; set n2 := n1 / 2
        have h1 := (pdbl n1 (by omega)).trans (primorial_mono (by omega : 2 * n1 ≤ m))
        have h2 := (pdbl n2 (by omega)).trans (primorial_mono (by omega : 2 * n2 ≤ n1))
        have h3 : 30 ≤ primorial n2 := p5 ▸ primorial_mono (by omega)
        have : 30 * (n2 + 1) * (n1 + 1) ≤ primorial m := calc
          30 * (n2 + 1) * (n1 + 1) ≤ primorial n2 * (n2 + 1) * (n1 + 1) := by gcongr
          _ ≤ primorial n1 * (n1 + 1) := by gcongr
          _ ≤ primorial m := h1
        have : m + 1 ≤ 2 * (n1 + 1) := by omega
        have : m + 1 ≤ 4 * (n2 + 1) := by omega
        nlinarith
      have hsq : (3 : ℝ) * m ^ 2 ≤ primorial m := by exact_mod_cast hpsq
      have hm20 : (20 : ℝ) ≤ m := by exact_mod_cast (show 20 ≤ m by omega)
      rw [show (1 : ℝ) / 3 * (1 / ((m : ℝ) - 1) - 1 / m) = 1 / (3 * (m * ((m : ℝ) - 1))) by
        have : (m : ℝ) ≠ 0 := by linarith
        have : (m : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have hbsum (K : ℕ) (hK : 19 ≤ K) : ∑ m ∈ Finset.Icc 5 K, bnd m = 2 / 30 + 13 / 210 + (1 / 3) * (1 / 19 - 1 / (K : ℝ)) := by
    induction K, hK using Nat.le_induction with
    | base => simp only [bnd]; norm_num [Finset.sum_Icc_succ_top]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [bnd, show ¬k + 1 ≤ 6 by omega, show ¬k + 1 ≤ 19 by omega, if_false]
      push_cast; simp only [add_sub_cancel_right]
      have : (19 : ℝ) ≤ k := by exact_mod_cast hk
      have : (k : ℝ) ≠ 0 := by linarith
      have : (k : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
  calc ∑ m ∈ Finset.Icc 5 D, (1 : ℝ) / primorial m
      ≤ ∑ m ∈ Finset.Icc 5 D, bnd m := Finset.sum_le_sum fun m hm => hinv m (Finset.mem_Icc.mp hm).1
    _ ≤ ∑ m ∈ Finset.Icc 5 (max D 19), bnd m := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc le_rfl (le_max_left _ _)) fun m hm _ => (by positivity : (0 : ℝ) ≤ 1 / primorial m).trans (hinv m (Finset.mem_Icc.mp hm).1)
    _ = 2 / 30 + 13 / 210 + (1 / 3) * (1 / 19 - 1 / ((max D 19 : ℕ) : ℝ)) := hbsum _ (le_max_right _ _)
    _ ≤ 3 / 20 := by have : (0 : ℝ) ≤ 1 / ((max D 19 : ℕ) : ℝ) := (by positivity); linarith

open Classical in
private lemma count_main {q : ℕ → ℕ} (hq : StrictMono q) (hp : ∀ n, (q n).Prime) (hg : Monotone (g q))
    (n D : ℕ) : ((((Finset.range n).filter (g q · ≤ D)).card : ℕ) : ℝ) ≤ 3 + (23 / 20) * D := by
  have hfib : ((Finset.range n).filter (g q · ≤ D)).card ≤ ∑ d ∈ Finset.Icc 1 D, (S q n d).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g q) (t := Finset.Icc 1 D)]
    · exact Finset.sum_le_sum fun d _ => Finset.card_le_card fun x hx => by
        simp only [S, Finset.mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
    · intro x hx; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
      have := hq (show x < x + 1 by omega)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by unfold g at hx ⊢; omega))
  let E2 (d : ℕ) : ℕ := if ∃ i, q i = 2 ∧ g q i = d then 1 else 0
  let E3 (d : ℕ) : ℕ := if ∃ i, q i = 3 ∧ g q i = d then 1 else 0
  let A (d : ℕ) : ℕ := if 2 ∣ d ∧ ¬3 ∣ d then 1 else 0
  let B (d : ℕ) : ℕ := if 6 ∣ d then ((Finset.Icc 1 D).filter (primorial · ∣ d)).card else 0
  have hpt (d : ℕ) (hd : d ∈ Finset.Icc 1 D) : (S q n d).card ≤ E2 d + E3 d + A d + B d := by
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    by_cases h2 : 2 ∣ d
    · by_cases h3 : 3 ∣ d
      · have h6 : 6 ∣ d := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
        have hex : ∃ p, p.Prime ∧ ¬p ∣ d := ⟨(d + 1).minFac, Nat.minFac_prime (by omega), fun h =>
          (Nat.minFac_prime (show d + 1 ≠ 1 by omega)).one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp (Nat.minFac_dvd (d + 1))))⟩
        set p := Nat.find hex; have hpP := Nat.find_spec hex
        have hp1 : p ≤ d + 1 := (Nat.find_min' hex ⟨Nat.minFac_prime (by omega), fun h =>
          (Nat.minFac_prime (show d + 1 ≠ 1 by omega)).one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp (Nat.minFac_dvd (d + 1))))⟩).trans (Nat.minFac_le (by omega))
        have hb := run_bound hq hp hg n d p hd1 hpP.1 hpP.2 hp1
        have hsub : Finset.Icc 1 (p - 1) ⊆ (Finset.Icc 1 D).filter (primorial · ∣ d) := fun m hm => by
          rw [Finset.mem_Icc] at hm; rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hm.1, by omega⟩, Finset.prod_primes_dvd _ (fun _ ha => (Finset.mem_filter.mp ha).2.prime) fun a ha => ?_⟩
          have ha' := Finset.mem_filter.mp ha; have := Finset.mem_range.mp ha'.1
          by_contra hna; exact Nat.find_min hex (by omega) ⟨ha'.2, hna⟩
        have hc := Finset.card_le_card hsub; simp only [Nat.card_Icc] at hc
        simp only [B, if_pos h6]; omega
      · have hb := run_bound hq hp hg n d 3 hd1 Nat.prime_three h3 (by obtain ⟨c, hc⟩ := h2; omega)
        simp only [A, E3, if_pos (And.intro h2 h3)]
        split_ifs with hex
        · omega
        · by_contra hc; push Not at hc
          have hne : (S q n d).Nonempty := Finset.card_pos.mp (by omega)
          set s := (S q n d).min' hne; have hrun := run_long hg n d 2 (by omega) hne
          have h1 := q_ap hq s d 1 fun j hj => hrun j (by omega)
          have h2' := q_ap hq s d 2 fun j hj => hrun j (by omega)
          apply hex ⟨s, ?_, by simpa using hrun 0 (by omega)⟩
          have e (x : ℕ) (hx : x.Prime) (h3' : x % 3 = 0) : x = 3 :=
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).mp (Nat.dvd_of_mod_eq_zero h3')).symm
          have e0 := e _ (hp s); have e1 := e _ (hp (s + 1)); have e2 := e _ (hp (s + 2))
          rw [h1, one_mul] at e1; rw [h2'] at e2; have := (hp s).two_le
          have h3' : d % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
          have hcases : q s % 3 = 0 ∨ (q s + d) % 3 = 0 ∨ (q s + 2 * d) % 3 = 0 := by rcases (by omega : d % 3 = 1 ∨ d % 3 = 2) with h | h <;> omega
          rcases hcases with h | h | h <;> [exact e0 h; (have := e1 h; omega); (have := e2 h; omega)]
    · have hb := run_bound hq hp hg n d 2 hd1 Nat.prime_two h2 (by omega)
      simp only [E2]; split_ifs with hex
      · omega
      · rcases Nat.eq_zero_or_pos (S q n d).card with h | h
        · omega
        · exfalso; obtain ⟨i, hi⟩ := Finset.card_pos.mp h; have hgi : g q i = d := (Finset.mem_filter.mp hi).2
          refine hex ⟨i, ?_, hgi⟩
          rcases (hp i).eq_two_or_odd' with h2' | ⟨a, ha⟩
          · exact h2'
          · rcases (hp (i + 1)).eq_two_or_odd' with h3' | ⟨b, hb'⟩
            · have := hq (show i < i + 1 by omega); have := (hp i).two_le; omega
            · exfalso; have := q_succ hq i; exact h2 ⟨b - a, by omega⟩
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have huniq (c : ℕ) : ((Finset.Icc 1 D).filter fun d => ∃ i, q i = c ∧ g q i = d).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      obtain ⟨i, hi, rfl⟩ := (Finset.mem_filter.mp ha).2; obtain ⟨j, hj, rfl⟩ := (Finset.mem_filter.mp hb).2
      rw [hq.injective (hi.trans hj.symm)]
  have hE2 : ((∑ d ∈ Finset.Icc 1 D, E2 d : ℕ) : ℝ) ≤ 1 := by simp only [E2, Finset.sum_boole]; exact_mod_cast huniq 2
  have hE3 : ((∑ d ∈ Finset.Icc 1 D, E3 d : ℕ) : ℝ) ≤ 1 := by simp only [E3, Finset.sum_boole]; exact_mod_cast huniq 3
  have hI : Finset.Icc 1 D = Finset.Ioc 0 D := by ext; simp; omega
  have hcm (k : ℕ) (hk : 0 < k) : (((Finset.Icc 1 D).filter (k ∣ ·)).card : ℝ) ≤ D / k := by
    rw [hI, Nat.Ioc_filter_dvd_card_eq_div, le_div_iff₀ (by exact_mod_cast hk)]
    exact_mod_cast Nat.div_mul_le_self D k
  have hA : ((∑ d ∈ Finset.Icc 1 D, A d : ℕ) : ℝ) ≤ D / 3 + 1 := by
    simp only [A, Finset.sum_boole, hI]
    have hsplit : (Finset.Ioc 0 D).filter (2 ∣ ·) = (Finset.Ioc 0 D).filter (fun d => 2 ∣ d ∧ ¬3 ∣ d) ∪ (Finset.Ioc 0 D).filter (6 ∣ ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hx, h2⟩ => if h3 : 3 ∣ x then Or.inr ⟨hx, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3⟩ else Or.inl ⟨hx, h2, h3⟩, ?_⟩
      rintro (⟨hx, h2, _⟩ | ⟨hx, h6⟩) <;> [exact ⟨hx, h2⟩; exact ⟨hx, dvd_trans (by norm_num) h6⟩]
    have hdj : Disjoint ((Finset.Ioc 0 D).filter fun d => 2 ∣ d ∧ ¬3 ∣ d) ((Finset.Ioc 0 D).filter (6 ∣ ·)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h6 => h1.2 (dvd_trans (by norm_num) h6)
    have hc := Finset.card_union_of_disjoint hdj
    rw [← hsplit, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hc
    have hcR : (((Finset.Ioc 0 D).filter fun d => 2 ∣ d ∧ ¬3 ∣ d).card : ℝ) + ((D / 6 : ℕ) : ℝ) = ((D / 2 : ℕ) : ℝ) := by exact_mod_cast hc.symm
    have e1 : ((D / 2 : ℕ) : ℝ) ≤ D / 2 := (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast Nat.div_mul_le_self D 2)
    have e2 : (D : ℝ) < (((D / 6 : ℕ) : ℝ) + 1) * 6 := by exact_mod_cast (show D < (D / 6 + 1) * 6 by omega)
    push_cast; linarith
  have hB : ((∑ d ∈ Finset.Icc 1 D, B d : ℕ) : ℝ) ≤ 4 * ((D : ℝ) / 6) + D * (3 / 20) := by
    have hBswap : ∑ d ∈ Finset.Icc 1 D, B d = ∑ m ∈ Finset.Icc 1 D, ((Finset.Icc 1 D).filter fun d => 6 ∣ d ∧ primorial m ∣ d).card := by
      simp only [B, Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => by by_cases h6 : 6 ∣ m <;> simp [h6]
    rw [hBswap]; push_cast
    refine (Finset.sum_le_sum fun m _ => ?_ : _ ≤ ∑ m ∈ Finset.Icc 1 D, if m ≤ 4 then (D : ℝ) / 6 else D * (1 / primorial m)).trans ?_
    · split_ifs
      · exact (show (((Finset.Icc 1 D).filter fun d => 6 ∣ d ∧ primorial m ∣ d).card : ℝ) ≤ (((Finset.Icc 1 D).filter (6 ∣ ·)).card : ℝ) by
          exact_mod_cast Finset.card_le_card fun _ hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩).trans (hcm 6 (by norm_num))
      · rw [mul_one_div]
        exact (show (((Finset.Icc 1 D).filter fun d => 6 ∣ d ∧ primorial m ∣ d).card : ℝ) ≤ (((Finset.Icc 1 D).filter (primorial m ∣ ·)).card : ℝ) by
          exact_mod_cast Finset.card_le_card fun _ hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩).trans (hcm (primorial m) (primorial_pos m))
    · rw [Finset.sum_ite]; gcongr
      · rw [Finset.sum_const, nsmul_eq_mul]
        have : (((Finset.Icc 1 D).filter (· ≤ 4)).card : ℝ) ≤ 4 := by
          exact_mod_cast (Finset.card_le_card (show (Finset.Icc 1 D).filter (· ≤ 4) ⊆ Finset.Icc 1 4 from fun _ hx => by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega)).trans_eq (by simp)
        nlinarith [show (0 : ℝ) ≤ D / 6 by positivity]
      · rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hx => by simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega) fun _ _ _ => by positivity).trans (tail D)) (by positivity)
  have hfibR : ((((Finset.range n).filter (g q · ≤ D)).card : ℕ) : ℝ) ≤
      ((∑ d ∈ Finset.Icc 1 D, E2 d : ℕ) : ℝ) + ((∑ d ∈ Finset.Icc 1 D, E3 d : ℕ) : ℝ) +
      ((∑ d ∈ Finset.Icc 1 D, A d : ℕ) : ℝ) + ((∑ d ∈ Finset.Icc 1 D, B d : ℕ) : ℝ) := by
    exact_mod_cast hfib.trans hsum
  linarith

end OMA455

open OMA455 in
theorem OMA.solution : type_of% @Erdos455.erdos_455.variants.liminf := fun q hq h => by
  have hp : ∀ n, (q n).Prime := fun n => (h n).1
  have hg : Monotone (g q) := monotone_nat_of_le_succ fun n => by have := (h n).2; unfold g; omega
  have hgl (i : ℕ) : ((i : ℝ) - 2) / (23 / 20) ≤ g q i := by
    have hm := count_main hq hp hg (i + 1) (g q i)
    rw [Finset.filter_true_of_mem fun j hj => hg (by have := Finset.mem_range.mp hj; omega), Finset.card_range] at hm
    push_cast at hm; rw [div_le_iff₀ (by norm_num)]; linarith
  have hqs (n : ℕ) : q n = q 0 + ∑ i ∈ Finset.range n, g q i := by
    induction n with | zero => simp | succ k ih => rw [q_succ hq, ih, Finset.sum_range_succ]; ring
  have hsid (n : ℕ) : ∑ i ∈ Finset.range n, (((i : ℝ) - 2) / (23 / 20)) = ((n : ℝ) * (n - 1) / 2 - 2 * n) / (23 / 20) := by
    induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal (9 / 25) ≤ (q n : ENNReal) / n ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 100] with n hn
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hl : (9 / 25 : ℝ) * n ^ 2 ≤ q n := by
      have h1 : (q n : ℝ) = q 0 + ∑ i ∈ Finset.range n, (g q i : ℝ) := by rw [hqs n]; push_cast; ring
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hgl i
      rw [hsid] at h2
      have : (9 / 25 : ℝ) * n ^ 2 ≤ ((n : ℝ) * (n - 1) / 2 - 2 * n) / (23 / 20) := by rw [le_div_iff₀ (by norm_num)]; nlinarith
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) (q 0)]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)),
      show ENNReal.ofReal (9 / 25) * (n : ENNReal) ^ 2 = ENNReal.ofReal ((9 / 25) * (n : ℝ) ^ 2) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast],
      show (q n : ENNReal) = ENNReal.ofReal (q n : ℝ) by rw [ENNReal.ofReal_natCast]]
    exact ENNReal.ofReal_le_ofReal hl
  refine lt_of_lt_of_le ?_ (Filter.le_liminf_of_le (by isBoundedDefault) hev)
  have e : (0.352 : ENNReal) = ENNReal.ofReal 0.352 := by rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; rfl
  rw [e, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
