import OMAStatements.S_mo_394240

namespace MO394240Proof

open Finset OMA.S_mo_394240

lemma sum_Icc_id (N : ℕ) : ∑ k ∈ Icc 1 N, k = N * (N + 1) / 2 := by
  have h2 : (∑ k ∈ Icc 1 N, k) * 2 = N * (N + 1) := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring
  rw [← h2, Nat.mul_div_cancel _ two_pos]

lemma roughSum_eq (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hnd : L.Nodup) (N : ℕ) :
    roughSum L N = ∑ k ∈ (Icc 1 N).filter (fun k => ∀ p ∈ L, ¬ p ∣ k), k := by
  induction L generalizing N with
  | nil => simp [roughSum, sum_Icc_id]
  | cons p ps ih =>
    have hp0 : p.Prime := hp p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hpn : p ∉ ps := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    rw [roughSum, ih hps hnd' N, ih hps hnd' (N / p)]
    set s := (Icc 1 N).filter (fun k => ∀ q ∈ ps, ¬ q ∣ k)
    have h1 : s.filter (fun k => ¬ p ∣ k) =
        (Icc 1 N).filter (fun k => ∀ q ∈ p :: ps, ¬ q ∣ k) := by
      ext k; simp only [s, mem_filter, List.forall_mem_cons]; tauto
    have h2 : s.filter (fun k => p ∣ k) =
        ((Icc 1 (N / p)).filter (fun k => ∀ q ∈ ps, ¬ q ∣ k)).image (p * ·) := by
      ext k
      simp only [s, mem_filter, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨⟨hk1, hkN⟩, hgood⟩, j, rfl⟩
        refine ⟨j, ⟨⟨?_, ?_⟩, fun q hq hqj => hgood q hq (dvd_mul_of_dvd_right hqj p)⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos j with h | h
          · subst h; simp at hk1
          · exact h
        · exact (Nat.le_div_iff_mul_le hp0.pos).2 (by rw [Nat.mul_comm]; exact hkN)
      · rintro ⟨j, ⟨⟨hj1, hjN⟩, hgood⟩, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, fun q hq hqk => ?_⟩, dvd_mul_right p j⟩
        · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp0.ne_zero (by omega))
        · have := (Nat.le_div_iff_mul_le hp0.pos).1 hjN
          rw [Nat.mul_comm]; exact this
        · rcases (Nat.Prime.dvd_mul (hps q hq)).1 hqk with h | h
          · have := (Nat.prime_dvd_prime_iff_eq (hps q hq) hp0).1 h
            subst this; exact hpn hq
          · exact hgood q hq h
    have key : ∑ k ∈ s, k = ∑ k ∈ (Icc 1 N).filter (fun k => ∀ q ∈ p :: ps, ¬ q ∣ k), k +
        p * ∑ k ∈ (Icc 1 (N / p)).filter (fun k => ∀ q ∈ ps, ¬ q ∣ k), k := by
      rw [← sum_filter_add_sum_filter_not s (fun k => p ∣ k), h1, h2,
        sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0.pos h), mul_sum, add_comm]
    omega

theorem solve : ∀ N : ℕ,
    let small := (range ((N - 1).sqrt + 1)).filter Nat.Prime
    (∑ p ∈ (range N).filter Nat.Prime, p) =
      (∑ p ∈ small, p) + (roughSum (small.sort (· ≤ ·)) (N - 1) - 1) := by
  intro N
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N <;> simp [Finset.filter_singleton, Nat.not_prime_zero, roughSum]
  intro small
  have hR := roughSum_eq (small.sort (· ≤ ·))
    (fun p hp => (mem_filter.1 ((mem_sort _).1 hp)).2) (sort_nodup _ _) (N - 1)
  rw [hR]
  have hmem : ∀ p, p ∈ small.sort (· ≤ ·) ↔ p.Prime ∧ p ≤ (N - 1).sqrt := by
    intro p
    rw [mem_sort, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
  set big := (Icc 1 (N - 1)).filter (fun k => k.Prime ∧ (N - 1).sqrt < k) with hbig
  have hset : (Icc 1 (N - 1)).filter (fun k => ∀ p ∈ small.sort (· ≤ ·), ¬ p ∣ k) =
      insert 1 big := by
    ext k
    simp only [mem_filter, mem_Icc, mem_insert, hbig, hmem]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, hgood⟩
      by_cases h1 : k = 1
      · exact Or.inl h1
      right
      by_cases hpk : k.Prime
      · refine ⟨⟨hk1, hkN⟩, hpk, ?_⟩
        by_contra hle
        exact hgood k ⟨hpk, by omega⟩ dvd_rfl
      · exfalso
        have hk2 : 0 < k := by omega
        have hmf := Nat.minFac_sq_le_self hk2 hpk
        have hmp : k.minFac.Prime := Nat.minFac_prime h1
        refine hgood k.minFac ⟨hmp, ?_⟩ (Nat.minFac_dvd k)
        rw [Nat.le_sqrt]; rw [pow_two] at hmf; omega
    · rintro (rfl | ⟨⟨hk1, hkN⟩, hpk, hlt⟩)
      · refine ⟨⟨le_rfl, by omega⟩, fun p hp hd => ?_⟩
        exact hp.1.one_lt.ne' (Nat.dvd_one.1 hd)
      · refine ⟨⟨hk1, hkN⟩, fun p hp hd => ?_⟩
        have := (Nat.prime_dvd_prime_iff_eq hp.1 hpk).1 hd
        omega
  have h1big : 1 ∉ big := by simp [hbig, Nat.not_prime_one]
  rw [hset, sum_insert h1big, Nat.add_sub_cancel_left]
  have hunion : (range N).filter Nat.Prime = small ∪ big := by
    ext k
    simp only [small, hbig, mem_filter, mem_range, mem_union, mem_Icc]
    have hs : (N - 1).sqrt ≤ N - 1 := Nat.sqrt_le_self _
    constructor
    · rintro ⟨hk, hp⟩
      by_cases hle : k ≤ (N - 1).sqrt
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨hp.one_lt.le, by omega⟩, hp, by omega⟩
    · rintro (⟨hk, hp⟩ | ⟨⟨_, hk⟩, hp, _⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
  have hdisj : Disjoint small big := by
    rw [disjoint_left]
    intro k hks hkb
    simp only [small, hbig, mem_filter, mem_range, mem_Icc] at hks hkb
    omega
  rw [hunion, sum_union hdisj]

end MO394240Proof

theorem OMA.solution : type_of% @OMA.S_mo_394240.main := MO394240Proof.solve
