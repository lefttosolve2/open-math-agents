import OMAStatements.S_mo_299073

namespace OMA.Helpers

open OMA.S_mo_299073

theorem mo299073_prime_dvd {q y : ℕ} (hq : q.Prime) (h : q ∣ primorial y) : q ≤ y := by
  unfold primorial at h
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have := (Nat.prime_dvd_prime_iff_eq hq hp.2).mp hqp
  omega

theorem mo299073_cop (m y : ℕ) (hm : 1 < m) :
    Nat.Coprime m (primorial y) ↔ y < m.minFac := by
  constructor
  · intro hc
    by_contra hle
    push Not at hle
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have h1 : m.minFac ∣ m := Nat.minFac_dvd m
    have h2 : m.minFac ∣ primorial y := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp⟩
    have := Nat.eq_one_of_dvd_coprimes hc h1 h2
    exact hp.one_lt.ne' this
  · intro hlt
    apply Nat.coprime_of_dvd
    intro k hk hkm hky
    have h1 := mo299073_prime_dvd hk hky
    have h2 := Nat.minFac_le_of_dvd hk.two_le hkm
    omega

theorem mo299073_part1 (a : ℕ → ℕ) (x y : ℕ) :
    (surviving a x y).card =
      ∑ p ∈ Finset.Ioc y ((Finset.Icc 1 x).sup a),
        ((Finset.Icc 1 x).filter (fun n => 1 < a n ∧ (a n).minFac = p)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun n => (a n).minFac)
    (t := Finset.Ioc y ((Finset.Icc 1 x).sup a))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    ext n
    simp only [surviving, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    constructor
    · rintro ⟨⟨hn, h1, _⟩, h2⟩
      exact ⟨hn, h1, h2⟩
    · rintro ⟨hn, h1, h2⟩
      exact ⟨⟨hn, h1, (mo299073_cop _ _ h1).mpr (h2 ▸ hp.1)⟩, h2⟩
  · intro n hn
    rw [Finset.mem_coe, surviving, Finset.mem_filter] at hn
    obtain ⟨hn, h1, hc⟩ := hn
    rw [Finset.mem_coe, Finset.mem_Ioc]
    refine ⟨(mo299073_cop _ _ h1).mp hc, ?_⟩
    exact (Nat.minFac_le (by omega)).trans (Finset.le_sup (f := a) hn)

theorem mo299073_part2 (x y : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 x) :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ (∀ N, ∃ n ≥ N, a n = 1) ∧ surviving a x y = S := by
  classical
  obtain ⟨p, hpy, hp⟩ := Nat.exists_infinite_primes (y + 1)
  refine ⟨fun n => if n ∈ S then p else 1, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs
    · exact hp.pos
    · exact one_pos
  · intro N
    refine ⟨N + x + 1, by omega, ?_⟩
    have : N + x + 1 ∉ S := by
      intro h
      have := Finset.mem_Icc.mp (hS h)
      omega
    simp [this]
  · ext n
    simp only [surviving, Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, -⟩
      by_contra hn
      simp [hn] at h1
    · intro hn
      refine ⟨hS hn, ?_, ?_⟩
      · simp [hn, hp.one_lt]
      · simp only [hn, if_true]
        rw [mo299073_cop p y hp.one_lt, hp.minFac_eq]
        omega

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_299073.main :=
  ⟨OMA.Helpers.mo299073_part1, OMA.Helpers.mo299073_part2⟩
