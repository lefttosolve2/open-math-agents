import OMAStatements.S_oeis_a400974

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a400974

namespace OMA.Proof_oeis_a400974

private lemma odd_ne_zero {u : ℕ} (hu : Odd u) : u ≠ 0 := by
  rintro rfl
  exact Nat.not_odd_zero hu

private lemma factorization_two_pow_mul_odd (e : ℕ) {u : ℕ} (hu : Odd u) :
    (2 ^ e * u).factorization 2 = e := by
  have hu0 : u ≠ 0 := odd_ne_zero hu
  have h2 : ¬ 2 ∣ u := by
    intro h
    exact Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr h)
  rw [Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h2, add_zero]

private lemma pow_two_mul_odd_inj {e₁ e₂ u₁ u₂ : ℕ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (h : 2 ^ e₁ * u₁ = 2 ^ e₂ * u₂) : e₁ = e₂ ∧ u₁ = u₂ := by
  have he : e₁ = e₂ := by
    have hf := congrArg (fun x => x.factorization 2) h
    simpa [factorization_two_pow_mul_odd e₁ hu₁, factorization_two_pow_mul_odd e₂ hu₂] using hf
  refine ⟨he, ?_⟩
  subst he
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

private lemma mem_divisors_iff_exists_pow_mul_odd {n d : ℕ} (hn : n ≠ 0) :
    d ∈ n.divisors ↔
      ∃ e ≤ n.factorization 2, ∃ u ∈ n.divisors.filter Odd, d = 2 ^ e * u := by
  constructor
  · intro hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
    let e := d.factorization 2
    let u := d / 2 ^ e
    have hpow_dvd : 2 ^ e ∣ d := Nat.ordProj_dvd d 2
    have hdeq : 2 ^ e * u = d := Nat.mul_div_cancel' hpow_dvd
    have hem : e ≤ n.factorization 2 :=
      (Nat.factorization_le_iff_dvd hd0 hn).mpr hdn 2
    have hu_dvd : u ∣ n := dvd_trans (Nat.div_dvd_of_dvd hpow_dvd) hdn
    have hu_odd : Odd u := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2u
      have hpow1 : 2 ^ (e + 1) ∣ d := by
        rw [pow_succ, ← hdeq]
        exact Nat.mul_dvd_mul_left (2 ^ e) h2u
      have hle : e + 1 ≤ d.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0).mp hpow1
      omega
    exact ⟨e, hem, u, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd, hn⟩, hu_odd⟩, hdeq.symm⟩
  · rintro ⟨e, hem, u, hu, rfl⟩
    rw [Finset.mem_filter, Nat.mem_divisors] at hu
    have h2n : 2 ^ e ∣ n := dvd_trans (pow_dvd_pow 2 hem) (Nat.ordProj_dvd n 2)
    have hcop : Nat.Coprime (2 ^ e) u := by
      apply Nat.Coprime.pow_left
      rw [Nat.prime_two.coprime_iff_not_dvd]
      intro h2u
      exact Nat.not_even_iff_odd.mpr hu.2 (even_iff_two_dvd.mpr h2u)
    exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd h2n hu.1.1, hn⟩

private lemma blockEnds_divisors_eq (n : ℕ) (hn : n ≠ 0) :
    blockEnds n.divisors 2 =
      (blockEnds (n.divisors.filter Odd) (2 ^ (n.factorization 2 + 1))).image
        (fun u => 2 ^ n.factorization 2 * u) := by
  set m := n.factorization 2
  set O := n.divisors.filter Odd
  ext d
  simp only [Finset.mem_image, blockEnds, Finset.mem_filter]
  constructor
  · rintro ⟨hd, hmax⟩
    obtain ⟨e, hem, u, huO, rfl⟩ := (mem_divisors_iff_exists_pow_mul_odd hn).mp hd
    have hu_pos : 0 < u := Nat.pos_of_ne_zero (odd_ne_zero (Finset.mem_filter.mp huO).2)
    have heq : e = m := by
      by_contra hne
      have he1 : e + 1 ≤ m := by omega
      have hy : 2 ^ (e + 1) * u ∈ n.divisors :=
        (mem_divisors_iff_exists_pow_mul_odd hn).mpr ⟨e + 1, he1, u, huO, rfl⟩
      have hlt : 2 ^ e * u < 2 ^ (e + 1) * u := by
        rw [pow_succ]
        have hpos : 0 < 2 ^ e * u := Nat.mul_pos (by positivity) hu_pos
        linarith
      have hgt := hmax (2 ^ (e + 1) * u) hy hlt
      rw [pow_succ] at hgt
      linarith
    subst heq
    refine ⟨u, ⟨huO, ?_⟩, rfl⟩
    intro v hvO huv
    by_contra hle
    replace hle : v ≤ 2 ^ (m + 1) * u := Nat.le_of_not_lt hle
    have hex : ∃ f, 2 ^ m * u < 2 ^ f * v :=
      ⟨m, Nat.mul_lt_mul_of_pos_left huv (by positivity)⟩
    classical
    let f₀ := Nat.find hex
    have hf₀_lt : 2 ^ m * u < 2 ^ f₀ * v := Nat.find_spec hex
    have hf₀_le : f₀ ≤ m := Nat.find_min' hex (Nat.mul_lt_mul_of_pos_left huv (by positivity))
    have hy_mem : 2 ^ f₀ * v ∈ n.divisors :=
      (mem_divisors_iff_exists_pow_mul_odd hn).mpr ⟨f₀, hf₀_le, v, hvO, rfl⟩
    have hgt : 2 * (2 ^ m * u) < 2 ^ f₀ * v := hmax _ hy_mem hf₀_lt
    cases hf₀_eq : f₀ with
    | zero =>
      rw [hf₀_eq, pow_zero, one_mul] at hgt
      rw [pow_succ] at hle
      linarith
    | succ k =>
      have hk : ¬ (2 ^ m * u < 2 ^ k * v) :=
        Nat.find_min hex (by omega : k < f₀)
      rw [hf₀_eq, pow_succ] at hgt
      linarith
  · rintro ⟨u, ⟨huO, humax⟩, rfl⟩
    refine ⟨(mem_divisors_iff_exists_pow_mul_odd hn).mpr ⟨m, le_rfl, u, huO, rfl⟩, ?_⟩
    intro y hy hlt
    obtain ⟨f, hfm, v, hvO, rfl⟩ := (mem_divisors_iff_exists_pow_mul_odd hn).mp hy
    have huv : u < v := by
      by_contra hvu
      replace hvu : v ≤ u := Nat.le_of_not_lt hvu
      have hpow : 2 ^ f ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hfm
      have hle : 2 ^ f * v ≤ 2 ^ m * u := Nat.mul_le_mul hpow hvu
      omega
    have hgt : 2 ^ (m + 1) * u < v := humax v hvO huv
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_pow f 2 (by omega)
    have hv_le : v ≤ 2 ^ f * v := Nat.le_mul_of_pos_left v h1
    rw [pow_succ] at hgt
    linarith

private lemma card_blockEnds_divisors_eq (n : ℕ) (hn : n ≠ 0) :
    (blockEnds n.divisors 2).card =
      (blockEnds (n.divisors.filter Odd) (2 ^ (n.factorization 2 + 1))).card := by
  rw [blockEnds_divisors_eq n hn, Finset.card_image_of_injective]
  exact mul_right_injective₀ (by positivity)

private lemma blockIndex_pow_mul_odd {n e u : ℕ} (hn : n ≠ 0) (he : e ≤ n.factorization 2)
    (hu : u ∈ n.divisors.filter Odd) :
    blockIndex n.divisors 2 (2 ^ e * u) =
      blockIndex (n.divisors.filter Odd) (2 ^ (n.factorization 2 + 1)) u := by
  set m := n.factorization 2
  set O := n.divisors.filter Odd
  unfold blockIndex
  rw [blockEnds_divisors_eq n hn, Finset.filter_image]
  have hfilt :
      (blockEnds O (2 ^ (m + 1))).filter (fun w => 2 ^ m * w < 2 ^ e * u) =
        (blockEnds O (2 ^ (m + 1))).filter (fun w => w < u) := by
    apply Finset.filter_congr
    intro w hw
    constructor
    · intro hlt
      by_contra hle
      replace hle : u ≤ w := Nat.le_of_not_lt hle
      have hpow : 2 ^ e ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) he
      have : 2 ^ e * u ≤ 2 ^ m * w := Nat.mul_le_mul hpow hle
      omega
    · intro hwu
      have hgt : 2 ^ (m + 1) * w < u := (Finset.mem_filter.mp hw).2 u hu hwu
      have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
      have hu_le : u ≤ 2 ^ e * u := Nat.le_mul_of_pos_left u h1
      rw [pow_succ] at hgt
      linarith
  rw [hfilt, Finset.card_image_of_injective]
  exact mul_right_injective₀ (by positivity)

private lemma main_proof : ∀ n : ℕ, 1 ≤ n → a n = A001511 n * A384230 n := by
  intro n hn1
  have hn : n ≠ 0 := by omega
  set m := n.factorization 2
  set O := n.divisors.filter Odd
  have hcard := card_blockEnds_divisors_eq n hn
  unfold a A384230 A001511 middleBlock
  change (if Odd (blockEnds n.divisors 2).card then
      n.divisors.filter (fun x => blockIndex n.divisors 2 x = (blockEnds n.divisors 2).card / 2)
    else ∅).card =
    (m + 1) * (if Odd (blockEnds O (2 ^ (m + 1))).card then
      O.filter (fun x => blockIndex O (2 ^ (m + 1)) x = (blockEnds O (2 ^ (m + 1))).card / 2)
    else ∅).card
  rw [hcard]
  split_ifs with hodd
  · set M := O.filter (fun x => blockIndex O (2 ^ (m + 1)) x = (blockEnds O (2 ^ (m + 1))).card / 2)
    have hset :
        n.divisors.filter (fun x => blockIndex n.divisors 2 x = (blockEnds O (2 ^ (m + 1))).card / 2) =
          (Finset.range (m + 1) ×ˢ M).image (fun p => 2 ^ p.1 * p.2) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range,
        Prod.exists, M]
      constructor
      · rintro ⟨hd, hidx⟩
        obtain ⟨e, hem, u, huO, rfl⟩ := (mem_divisors_iff_exists_pow_mul_odd hn).mp hd
        refine ⟨e, u, ⟨by omega, huO, ?_⟩, rfl⟩
        rw [← blockIndex_pow_mul_odd hn hem huO]
        exact hidx
      · rintro ⟨e, u, ⟨he, huO, hidx⟩, rfl⟩
        have hem : e ≤ m := by omega
        refine ⟨(mem_divisors_iff_exists_pow_mul_odd hn).mpr ⟨e, hem, u, huO, rfl⟩, ?_⟩
        rw [blockIndex_pow_mul_odd hn hem huO]
        exact hidx
    rw [hset, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_range]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, M, O] at hp₁ hp₂
      have ⟨h1, h2⟩ := pow_two_mul_odd_inj hp₁.2.1.2 hp₂.2.1.2 heq
      exact Prod.ext h1 h2
  · simp

end OMA.Proof_oeis_a400974

theorem OMA.solution : type_of% @OMA.S_oeis_a400974.main :=
  OMA.Proof_oeis_a400974.main_proof
