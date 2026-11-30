import OMAStatements.S_oeis_a398545

open OMA.S_oeis_a398545

namespace OMA.S_oeis_a398545.Proof

private noncomputable def nextPrime (k : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (k + 1))

private lemma nextPrime_gt (k : ℕ) : k < nextPrime k :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (k + 1))).1

private lemma nextPrime_prime (k : ℕ) : (nextPrime k).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (k + 1))).2

private noncomputable def seqPrime (k : ℕ) : ℕ → ℕ
  | 0 => nextPrime k
  | i + 1 => nextPrime (seqPrime k i)

private lemma seqPrime_prime (k i : ℕ) : (seqPrime k i).Prime := by
  cases i with
  | zero => exact nextPrime_prime k
  | succ i => exact nextPrime_prime (seqPrime k i)

private lemma seqPrime_strictMono (k : ℕ) : StrictMono (seqPrime k) :=
  strictMono_nat_of_lt_succ fun i => nextPrime_gt (seqPrime k i)

private lemma seqPrime_gt (k i : ℕ) : k < seqPrime k i :=
  lt_of_lt_of_le (nextPrime_gt k) ((seqPrime_strictMono k).monotone (Nat.zero_le i))

private lemma exists_permitted_attaining (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : Finset ℕ, Permitted n T ∧ a n ∈ T ∧ ∀ q ∈ T, q ≤ a n := by
  let T₀ : Finset ℕ := (Finset.range n).image (seqPrime (max n 2))
  have hT₀_card : T₀.card = n := by
    rw [Finset.card_image_of_injective _ (seqPrime_strictMono _).injective, Finset.card_range]
  have hT₀_perm : Permitted n T₀ := by
    refine ⟨hT₀_card, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      have hqp : (seqPrime (max n 2) i).Prime := seqPrime_prime _ i
      have hgt : max n 2 < seqPrime (max n 2) i := seqPrime_gt _ i
      exact ⟨hqp, hqp.odd_of_ne_two (by omega)⟩
    · intro r hr hrn
      refine ⟨0, hr.pos, ?_⟩
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      have hqp : (seqPrime (max n 2) i).Prime := seqPrime_prime _ i
      have hgt : max n 2 < seqPrime (max n 2) i := seqPrime_gt _ i
      intro hmod
      have hdvd : r ∣ seqPrime (max n 2) i := Nat.dvd_of_mod_eq_zero hmod
      rcases hqp.eq_one_or_self_of_dvd r hdvd with h1 | hself
      · exact hr.ne_one h1
      · omega
  have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
  have hne : {m : ℕ | ∃ T : Finset ℕ, Permitted n T ∧ m ∈ T ∧ ∀ q ∈ T, q ≤ m}.Nonempty :=
    ⟨T₀.max' hT₀_ne, T₀, hT₀_perm, Finset.max'_mem T₀ hT₀_ne, fun q hq => Finset.le_max' T₀ q hq⟩
  exact Nat.sInf_mem hne

private lemma not_dvd_of_abs_lt {p : ℕ} {d : ℤ} (_hpos : 0 < (p : ℤ))
    (hne : d ≠ 0) (hlt1 : -(p : ℤ) < d) (hlt2 : d < (p : ℤ)) : ¬ (p : ℤ) ∣ d := by
  rintro ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  subst hk0
  simp at hk
  exact hne hk

private lemma not_dvd_sub_neg_of_mod_ne {ℓ q c₀ : ℕ} (hc₀ : c₀ < ℓ) (hmod : q % ℓ ≠ c₀) :
    ¬ (ℓ : ℤ) ∣ -(q : ℤ) - -(c₀ : ℤ) := by
  intro hdvd
  have hdvd' : (ℓ : ℤ) ∣ (c₀ : ℤ) - (q : ℤ) := by
    have : (c₀ : ℤ) - (q : ℤ) = -(q : ℤ) - -(c₀ : ℤ) := by ring
    rwa [this]
  have hmod_eq : (q : ℤ) % (ℓ : ℤ) = (c₀ : ℤ) % (ℓ : ℤ) :=
    Int.modEq_iff_dvd.mpr hdvd'
  have hqmod : ((q % ℓ : ℕ) : ℤ) = (c₀ : ℤ) := by
    rw [Int.natCast_emod, hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  exact hmod (Int.ofNat.inj hqmod)

end OMA.S_oeis_a398545.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a398545.main := by
  classical
  intro hPTC n hn
  open OMA.S_oeis_a398545.Proof in
  obtain ⟨T, hT_perm, haT, hT_le⟩ := exists_permitted_attaining n hn
  rcases hT_perm with ⟨hT_card, hT_prime_odd, hT_cong⟩
  have ha_prime : (a n).Prime := (hT_prime_odd (a n) haT).1
  have ha_odd : Odd (a n) := (hT_prime_odd (a n) haT).2
  let S : Finset ℕ := (Finset.range (a n)).filter (fun p => p.Prime ∧ p ∉ T)
  let r : ℕ → ℕ := OMA.S_oeis_a398545.Proof.seqPrime (max (a n) n)
  have hr_prime : ∀ p, (r p).Prime := OMA.S_oeis_a398545.Proof.seqPrime_prime _
  have hr_inj : Function.Injective r := (OMA.S_oeis_a398545.Proof.seqPrime_strictMono _).injective
  have hr_gt : ∀ p, max (a n) n < r p := OMA.S_oeis_a398545.Proof.seqPrime_gt _
  let B : ℕ := n + ∑ p ∈ S, (r p - 1)
  let P_other : Finset ℕ := (Finset.Icc 2 B).filter (fun ℓ => ℓ.Prime ∧ ℓ ∉ S.image r)
  let Q_other : ℕ := ∏ ℓ ∈ P_other, ℓ
  let M : ℕ → ℕ := fun p => Q_other * ∏ p' ∈ S.erase p, r p'
  have hcop : ∀ p ∈ S, Nat.Coprime (r p) (M p) := by
    intro p hp
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.prod_right
      intro ℓ hℓ
      have hℓ' := (Finset.mem_filter.mp hℓ).2
      rw [Nat.coprime_primes (hr_prime p) hℓ'.1]
      intro heq
      exact hℓ'.2 (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    · apply Nat.Coprime.prod_right
      intro p' hp'
      rw [Nat.coprime_primes (hr_prime p) (hr_prime p')]
      intro heq
      exact (Finset.mem_erase.mp hp').1 (hr_inj heq).symm
  let u : ℕ → ℤ := fun p => Nat.gcdA (r p) (M p)
  let v : ℕ → ℤ := fun p => Nat.gcdB (r p) (M p)
  have hbez : ∀ p ∈ S, (r p : ℤ) * u p + (M p : ℤ) * v p = 1 := by
    intro p hp
    have hg := Nat.gcd_eq_gcd_ab (r p) (M p)
    rw [(hcop p hp).gcd_eq_one] at hg
    simpa [u, v] using hg.symm
  let h : ℕ → ℕ → ℤ := fun p j =>
    (-(a n : ℤ)) * ((r p : ℤ) * u p) + (-(p : ℤ) + (j : ℤ)) * ((M p : ℤ) * v p)
  have hh_mod_r : ∀ p ∈ S, ∀ j : ℕ, (r p : ℤ) ∣ h p j - (-(p : ℤ) + (j : ℤ)) := by
    intro p hp j
    refine ⟨u p * (-(a n : ℤ) - (-(p : ℤ) + (j : ℤ))), ?_⟩
    have hb := hbez p hp
    dsimp only [h]
    linear_combination (-(p : ℤ) + (j : ℤ)) * hb
  have hh_mod_M : ∀ p ∈ S, ∀ j : ℕ, (M p : ℤ) ∣ h p j - -(a n : ℤ) := by
    intro p hp j
    refine ⟨v p * (-(p : ℤ) + (j : ℤ) - -(a n : ℤ)), ?_⟩
    have hb := hbez p hp
    dsimp only [h]
    linear_combination (-(a n : ℤ)) * hb
  let H_aux : Finset ℤ := S.biUnion (fun p => (Finset.Ico 1 (r p)).image (h p))
  let H : Finset ℤ := T.image (fun q : ℕ => -(q : ℤ)) ∪ H_aux
  have hH_card : H.card ≤ B := by
    calc H.card ≤ (T.image (fun q : ℕ => -(q : ℤ))).card + H_aux.card := Finset.card_union_le _ _
      _ ≤ T.card + ∑ p ∈ S, ((Finset.Ico 1 (r p)).image (h p)).card :=
          add_le_add Finset.card_image_le Finset.card_biUnion_le
      _ ≤ n + ∑ p ∈ S, (r p - 1) := by
          rw [hT_card]
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro p _
          calc ((Finset.Ico 1 (r p)).image (h p)).card
              ≤ (Finset.Ico 1 (r p)).card := Finset.card_image_le
            _ = r p - 1 := Nat.card_Ico 1 (r p)
  have hAdm : ∀ ℓ : ℕ, ℓ.Prime → ∃ c : ℤ, ∀ x ∈ H, ¬ (ℓ : ℤ) ∣ x - c := by
    intro ℓ hℓ
    by_cases hBl : B < ℓ
    · let f : ℤ → ℕ := fun x => (x % (ℓ : ℤ)).toNat
      have hex : ∃ c₀ ∈ Finset.range ℓ, c₀ ∉ H.image f := by
        by_contra hall
        push Not at hall
        have hsub : Finset.range ℓ ⊆ H.image f := fun c hc => hall c hc
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        have hle2 : (H.image f).card ≤ B := le_trans Finset.card_image_le hH_card
        omega
      rcases hex with ⟨c₀, hc₀_mem, hc₀_not⟩
      have hc₀_lt : c₀ < ℓ := Finset.mem_range.mp hc₀_mem
      refine ⟨(c₀ : ℤ), ?_⟩
      intro x hx hdvd
      have hmod : x % (ℓ : ℤ) = (c₀ : ℤ) := by
        rcases hdvd with ⟨k, hk⟩
        have hxeq : x = (c₀ : ℤ) + (ℓ : ℤ) * k := by linarith
        rw [hxeq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hfx : f x = c₀ := by simp [f, hmod]
      exact hc₀_not (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
    · by_cases hmem : ℓ ∈ S.image r
      · rcases Finset.mem_image.mp hmem with ⟨p, hpS, rfl⟩
        have hp_lt : p < a n := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
        have hp_notT : p ∉ T := (Finset.mem_filter.mp hpS).2.2
        have hrp_gt : a n < r p := lt_of_le_of_lt (le_max_left _ _) (hr_gt p)
        refine ⟨-(p : ℤ), ?_⟩
        intro x hx
        rcases Finset.mem_union.mp hx with hxT | hxAux
        · rcases Finset.mem_image.mp hxT with ⟨q, hqT, rfl⟩
          have hq_le : q ≤ a n := hT_le q hqT
          have hpq : p ≠ q := fun heq => hp_notT (heq ▸ hqT)
          exact OMA.S_oeis_a398545.Proof.not_dvd_of_abs_lt
            (Int.natCast_pos.mpr (hr_prime p).pos) (by omega) (by omega) (by omega)
        · rcases Finset.mem_biUnion.mp hxAux with ⟨p', hp'S, hxImg⟩
          rcases Finset.mem_image.mp hxImg with ⟨j, hj, rfl⟩
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hj2 : j < r p' := (Finset.mem_Ico.mp hj).2
          by_cases hpp' : p' = p
          · subst p'
            intro hdvd
            have h1 := hh_mod_r p hpS j
            have hdvd_j : (r p : ℤ) ∣ (j : ℤ) := by
              have : (j : ℤ) = (h p j - -(p : ℤ)) - (h p j - (-(p : ℤ) + (j : ℤ))) := by ring
              rw [this]
              exact dvd_sub hdvd h1
            exact OMA.S_oeis_a398545.Proof.not_dvd_of_abs_lt
              (Int.natCast_pos.mpr (hr_prime p).pos) (by omega) (by omega) (by omega) hdvd_j
          · intro hdvd
            have hp_erase : p ∈ S.erase p' := Finset.mem_erase.mpr ⟨Ne.symm hpp', hpS⟩
            have hdvd_M : r p ∣ M p' :=
              dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem r hp_erase) Q_other
            have h1 : (r p : ℤ) ∣ h p' j - -(a n : ℤ) :=
              dvd_trans (Int.ofNat_dvd.mpr hdvd_M) (hh_mod_M p' hp'S j)
            have hdvd_diff : (r p : ℤ) ∣ (a n : ℤ) - (p : ℤ) := by
              have : (a n : ℤ) - (p : ℤ) = (h p' j - -(a n : ℤ)) - (h p' j - -(p : ℤ)) := by ring
              rw [this]
              exact dvd_sub h1 hdvd
            exact OMA.S_oeis_a398545.Proof.not_dvd_of_abs_lt
              (Int.natCast_pos.mpr (hr_prime p).pos) (by omega) (by omega) (by omega) hdvd_diff
      · have hℓ_P : ℓ ∈ P_other := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ.two_le, by omega⟩, hℓ, hmem⟩
        have hℓ_dvd_Q : ℓ ∣ Q_other := Finset.dvd_prod_of_mem _ hℓ_P
        have hex_c₀ : ∃ c₀ < ℓ, ∀ q ∈ T, q % ℓ ≠ c₀ := by
          by_cases hℓn : ℓ ≤ n
          · exact hT_cong ℓ hℓ hℓn
          · have hex : ∃ c₀ ∈ Finset.range ℓ, c₀ ∉ T.image (· % ℓ) := by
              by_contra hall
              push Not at hall
              have hsub : Finset.range ℓ ⊆ T.image (· % ℓ) := fun c hc => hall c hc
              have hle := Finset.card_le_card hsub
              rw [Finset.card_range] at hle
              have hle2 : (T.image (· % ℓ)).card ≤ n := by
                rw [← hT_card]; exact Finset.card_image_le
              omega
            rcases hex with ⟨c₀, hc₀_mem, hc₀_not⟩
            refine ⟨c₀, Finset.mem_range.mp hc₀_mem, ?_⟩
            intro q hq hmod
            exact hc₀_not (Finset.mem_image.mpr ⟨q, hq, hmod⟩)
        rcases hex_c₀ with ⟨c₀, hc₀_lt, hc₀_miss⟩
        refine ⟨-(c₀ : ℤ), ?_⟩
        intro x hx
        rcases Finset.mem_union.mp hx with hxT | hxAux
        · rcases Finset.mem_image.mp hxT with ⟨q, hqT, rfl⟩
          exact OMA.S_oeis_a398545.Proof.not_dvd_sub_neg_of_mod_ne hc₀_lt (hc₀_miss q hqT)
        · rcases Finset.mem_biUnion.mp hxAux with ⟨p, hpS, hxImg⟩
          rcases Finset.mem_image.mp hxImg with ⟨j, _, rfl⟩
          intro hdvd
          have hℓ_M : ℓ ∣ M p := dvd_mul_of_dvd_left hℓ_dvd_Q _
          have h1 : (ℓ : ℤ) ∣ h p j - -(a n : ℤ) :=
            dvd_trans (Int.ofNat_dvd.mpr hℓ_M) (hh_mod_M p hpS j)
          have h2 : (ℓ : ℤ) ∣ -(a n : ℤ) - -(c₀ : ℤ) := by
            have : -(a n : ℤ) - -(c₀ : ℤ) = (h p j - -(c₀ : ℤ)) - (h p j - -(a n : ℤ)) := by ring
            rw [this]
            exact dvd_sub hdvd h1
          exact OMA.S_oeis_a398545.Proof.not_dvd_sub_neg_of_mod_ne hc₀_lt (hc₀_miss (a n) haT) h2
  have hInf := hPTC H hAdm
  let M₀ : ℕ := max (2 * a n + 4) (S.sup (fun p => p + r p) + H.sup (fun x => x.natAbs) + 4)
  have hInf' : ({m : ℕ | ∀ x ∈ H, 0 < (m : ℤ) + x ∧ ((m : ℤ) + x).natAbs.Prime} \
      {m : ℕ | m ≤ M₀}).Infinite :=
    hInf.sdiff (Set.finite_le_nat M₀)
  refine hInf'.mono ?_
  intro m hm
  rcases hm with ⟨hmH, hmGt⟩
  have hm_gt : M₀ < m := Nat.lt_of_not_ge hmGt
  have hm_a : 2 * a n + 4 < m := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hm_sup : S.sup (fun p => p + r p) + H.sup (fun x => x.natAbs) + 4 < m :=
    lt_of_le_of_lt (le_max_right _ _) hm_gt
  have hT_sub_prime : ∀ q ∈ T, (m - q).Prime := by
    intro q hq
    have hq_le : q ≤ a n := hT_le q hq
    have hmemH : -(q : ℤ) ∈ H := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    have hpr := (hmH (-(q : ℤ)) hmemH).2
    have hnat : ((m : ℤ) + -(q : ℤ)).natAbs = m - q := by omega
    rwa [hnat] at hpr
  have hEven : Even m := by
    have hma_pr : (m - a n).Prime := hT_sub_prime (a n) haT
    have hma_odd : Odd (m - a n) := hma_pr.odd_of_ne_two (by omega)
    have hsum : m = (m - a n) + a n := by omega
    rw [hsum]
    exact hma_odd.add_odd ha_odd
  refine ⟨hEven, ?_⟩
  let G : ℕ → Prop := fun p => p.Prime ∧ p ≤ m / 2 ∧ (m - p).Prime
  have hG_T : ∀ q ∈ T, G q := by
    intro q hq
    have hq_le : q ≤ a n := hT_le q hq
    exact ⟨(hT_prime_odd q hq).1, by omega, hT_sub_prime q hq⟩
  have hG_S : ∀ p ∈ S, ¬ G p := by
    intro p hpS hGp
    have hp_lt : p < a n := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
    have hpr_le : p + r p ≤ S.sup (fun p => p + r p) := Finset.le_sup (f := fun p => p + r p) hpS
    have hr_dvd : r p ∣ m - p := by
      by_contra hndvd
      let rem : ℤ := ((p : ℤ) - (m : ℤ)) % (r p : ℤ)
      have hpos : (0 : ℤ) < (r p : ℤ) := Int.natCast_pos.mpr (hr_prime p).pos
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (ne_of_gt hpos)
      have hrem_lt : rem < (r p : ℤ) := Int.emod_lt_of_pos _ hpos
      have hrem_ne0 : rem ≠ 0 := by
        intro h0
        have hdvd_z : (r p : ℤ) ∣ (p : ℤ) - (m : ℤ) := Int.dvd_of_emod_eq_zero h0
        have hdvd_z2 : (r p : ℤ) ∣ ((m - p : ℕ) : ℤ) := by
          have : ((m - p : ℕ) : ℤ) = -((p : ℤ) - (m : ℤ)) := by omega
          rw [this]
          exact dvd_neg.mpr hdvd_z
        exact hndvd (Int.ofNat_dvd.mp hdvd_z2)
      let j : ℕ := rem.toNat
      have hj_eq : (j : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      have hj1 : 1 ≤ j := by omega
      have hj2 : j < r p := by omega
      have hmemH : h p j ∈ H := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpS, ?_⟩)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, rfl⟩
      have hpos_mh : 0 < (m : ℤ) + h p j := (hmH (h p j) hmemH).1
      have hpr_mh : ((m : ℤ) + h p j).natAbs.Prime := (hmH (h p j) hmemH).2
      have hrem_dvd : (r p : ℤ) ∣ (m : ℤ) + (-(p : ℤ) + (j : ℤ)) := by
        have hdiv : (r p : ℤ) ∣ ((p : ℤ) - (m : ℤ)) - rem :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod]; simp [rem])
        have heq : (m : ℤ) + (-(p : ℤ) + (j : ℤ)) = -(((p : ℤ) - (m : ℤ)) - rem) := by
          rw [hj_eq]; ring
        rw [heq]
        exact dvd_neg.mpr hdiv
      have hdvd_mh_z : (r p : ℤ) ∣ (m : ℤ) + h p j := by
        have heq : (m : ℤ) + h p j =
            ((m : ℤ) + (-(p : ℤ) + (j : ℤ))) + (h p j - (-(p : ℤ) + (j : ℤ))) := by ring
        rw [heq]
        exact dvd_add hrem_dvd (hh_mod_r p hpS j)
      have hdvd_mh : r p ∣ ((m : ℤ) + h p j).natAbs := by
        have heq : (((m : ℤ) + h p j).natAbs : ℤ) = (m : ℤ) + h p j := by omega
        exact Int.ofNat_dvd.mp (heq ▸ hdvd_mh_z)
      have hsup_h : (h p j).natAbs ≤ H.sup (fun x => x.natAbs) :=
        Finset.le_sup (f := fun x : ℤ => x.natAbs) hmemH
      have hlt_mh : r p < ((m : ℤ) + h p j).natAbs := by omega
      rcases hpr_mh.eq_one_or_self_of_dvd (r p) hdvd_mh with h1 | hself
      · exact (hr_prime p).ne_one h1
      · omega
    rcases hGp.2.2.eq_one_or_self_of_dvd (r p) hr_dvd with h1 | hself
    · exact (hr_prime p).ne_one h1
    · omega
  have hfilter : (Finset.range (a n)).filter G = T.erase (a n) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hp_lt, hGp⟩
      refine ⟨ne_of_lt hp_lt, ?_⟩
      by_contra hp_notT
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hGp.1, hp_notT⟩
      exact hG_S p hpS hGp
    · rintro ⟨hp_ne, hpT⟩
      have hp_le : p ≤ a n := hT_le p hpT
      exact ⟨lt_of_le_of_ne hp_le hp_ne, hG_T p hpT⟩
  have hcount : Nat.count G (a n) = n - 1 := by
    rw [Nat.count_eq_card_filter_range, hfilter, Finset.card_erase_of_mem haT, hT_card]
  change Nat.nth G (n - 1) = a n
  rw [← hcount]
  exact Nat.nth_count (hG_T (a n) haT)
