import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1

-- Credit: @gvisniuc
-- No nonabelian simple group has order n with 4 dividing n and 60 < n < 168. For most orders a
-- Sylow count forces a normal Sylow subgroup or an embedding into a small alternating group;
-- orders 132 and 144 use Burnside's transfer theorem, and order 120 uses the simplicity of A6.

open Equiv


/-- A nonabelian simple group is not commutative, so a commutative image with trivial kernel
is impossible. -/
lemma not_comm_of_injective_comm (S : Type) [Group S] (hnc : ¬ IsMulCommutative S)
    (M : Type) [CommGroup M] (ψ : S →* M) (hψ : Function.Injective ψ) : False :=
  hnc ⟨⟨fun a b => hψ (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Lemma A: a nonabelian simple group has no normal Sylow subgroup. -/
lemma sylow_card_ne_one (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p : ℕ) [hp : Fact p.Prime] (hpd : p ∣ Nat.card S) :
    Nat.card (Sylow p S) ≠ 1 := by
  intro h1
  haveI : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup S) (Sylow.normal_of_subsingleton P)
    with hb | ht
  · have hcard := P.card_eq_multiplicity
    rw [hb, Subgroup.card_bot] at hcard
    have hpos : 0 < (Nat.card S).factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp.out Nat.card_pos.ne' hpd
    have : 1 < p ^ (Nat.card S).factorization p := Nat.one_lt_pow hpos.ne' hp.out.one_lt
    omega
  · have hpg : IsPGroup p S := by
      intro g
      have hg : g ∈ (P : Subgroup S) := ht ▸ Subgroup.mem_top g
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, hg⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    have hnt := hpg.center_nontrivial
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hc | hc
    · rw [hc] at hnt
      exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hnt
    · apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have hb : b ∈ Subgroup.center S := hc ▸ Subgroup.mem_top b
      exact (Subgroup.mem_center_iff.mp hb a)

/-- Lemma B: a nonabelian simple group acting nontrivially on a finite set embeds in the
alternating group of that set. -/
lemma card_dvd_half_factorial (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (X : Type) [Fintype X] [DecidableEq X] [MulAction S X]
    (hnt : ∃ (g : S) (x : X), g • x ≠ x) :
    Nat.card S ∣ (Fintype.card X).factorial / 2 := by
  classical
  let φ : S →* Perm X := MulAction.toPermHom S X
  have hφ : ∀ g x, φ g x = g • x := fun g x => rfl
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker φ.normal_ker with h | h
    · exact h
    · obtain ⟨g, x, hgx⟩ := hnt
      have hg : g ∈ φ.ker := h ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at hg
      exact absurd (by rw [← hφ, hg]; rfl) hgx
  let ψ : S →* ℤˣ := Perm.sign.comp φ
  have hψ : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker with h | h
    · exact (not_comm_of_injective_comm S hnc ℤˣ ψ ((MonoidHom.ker_eq_bot_iff ψ).mp h)).elim
    · exact h
  have hrange : φ.range ≤ alternatingGroup X := by
    rintro _ ⟨g, rfl⟩
    have hg : g ∈ ψ.ker := hψ ▸ Subgroup.mem_top g
    exact hg
  have hntX : Nontrivial X := by
    obtain ⟨g, x, hgx⟩ := hnt
    exact ⟨⟨g • x, x, hgx⟩⟩
  have h1 : Nat.card S = Nat.card φ.range :=
    Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  have h2 : Nat.card φ.range ∣ Nat.card (alternatingGroup X) := Subgroup.card_dvd_of_le hrange
  have h3 : 2 * Nat.card (alternatingGroup X) = (Fintype.card X).factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm]
  rw [h1]
  have : Nat.card (alternatingGroup X) = (Fintype.card X).factorial / 2 := by omega
  rw [← this]
  exact h2

/-- Lemma C: the facts about the number of Sylow subgroups used below. -/
lemma sylow_count_facts (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p : ℕ) [hp : Fact p.Prime] (hpd : p ∣ Nat.card S) :
    Nat.card (Sylow p S) ∣ Nat.card S ∧ Nat.card (Sylow p S) % p = 1 ∧
      Nat.card (Sylow p S) ≠ 1 ∧
      (2 ≤ Nat.card (Sylow p S) → Nat.card S ∣ (Nat.card (Sylow p S)).factorial / 2) := by
  classical
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  refine ⟨(P.card_dvd_index).trans (P : Subgroup S).index_dvd_card, ?_, sylow_card_ne_one S hnc p hpd, ?_⟩
  · have h := card_sylow_modEq_one p S
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.out.one_lt] at h
    exact h
  · intro h2
    letI := Fintype.ofFinite (Sylow p S)
    have hnt : ∃ (g : S) (x : Sylow p S), g • x ≠ x := by
      obtain ⟨Q, R, hQR⟩ := (Finite.one_lt_card_iff_nontrivial.mp (by omega) : Nontrivial (Sylow p S))
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S Q R
      exact ⟨g, Q, by rw [hg]; exact fun h => hQR h.symm⟩
    have := card_dvd_half_factorial S hnc (Sylow p S) hnt
    rwa [← Nat.card_eq_fintype_card] at this

/-- One prime suffices when every admissible number of Sylow subgroups is impossible. -/
lemma rule_out_by_prime (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p : ℕ) (hp : p.Prime) (hpd : p ∣ Nat.card S)
    (hcheck : ∀ c < Nat.card S + 1, ¬ (c ∣ Nat.card S ∧ c % p = 1 ∧ c ≠ 1 ∧
      (2 ≤ c → Nat.card S ∣ c.factorial / 2))) : False := by
  haveI := Fact.mk hp
  obtain ⟨h1, h2, h3, h4⟩ := sylow_count_facts S hnc p hpd
  exact hcheck _ (Nat.lt_succ_of_le (Nat.le_of_dvd Nat.card_pos h1)) ⟨h1, h2, h3, h4⟩


/-- Commutativity of a commutative subgroup, stated elementwise. -/
lemma comm_of_subgroup {S : Type} [Group S] (H : Subgroup S) [h : IsMulCommutative H] :
    ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := fun a ha b hb =>
  congrArg Subtype.val (h.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

/-- Burnside's transfer theorem: an abelian self-normalizing Sylow subgroup has a normal
complement, which a simple group cannot have. -/
lemma burnside_contra (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (p : ℕ) [Fact p.Prime] (P : Sylow p S)
    (hcomm : ∀ a ∈ (P : Subgroup S), ∀ b ∈ (P : Subgroup S), a * b = b * a)
    (hnorm : Nat.card (Sylow p S) * Nat.card P = Nat.card S)
    (h1 : 1 < Nat.card P) (h2 : Nat.card P < Nat.card S) : False := by
  classical
  have hNle : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    have hidx := P.card_eq_index_normalizer
    have hmul := (Subgroup.normalizer (P : Set S)).card_mul_index
    rw [← hidx] at hmul
    have hcardN : Nat.card (Subgroup.normalizer (P : Set S)) = Nat.card P := by
      have hc : 0 < Nat.card (Sylow p S) := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hc
      rw [hmul, mul_comm, hnorm]
    have heq : (P : Subgroup S) = Subgroup.normalizer (P : Set S) :=
      Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (le_of_eq hcardN)
    rw [← heq]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact hcomm y hy x hx
  have hc := MonoidHom.ker_transferSylow_isComplement' P hNle
  have hmul := hc.card_mul_card
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker (MonoidHom.transferSylow P hNle))
    with hb | ht
  · rw [hb, Subgroup.card_bot] at hmul
    omega
  · rw [ht, Subgroup.card_top] at hmul
    nlinarith

lemma no_simple_132 (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hn : Nat.card S = 132) : False := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 11 S))
  obtain ⟨h1, h2, h3, -⟩ := sylow_count_facts S hnc 11 (by rw [hn]; norm_num)
  have hc : Nat.card (Sylow 11 S) = 12 := by
    have key : ∀ c < 133, c ∣ 132 → c % 11 = 1 → c ≠ 1 → c = 12 := by decide
    rw [hn] at h1
    exact key _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h1)) h1 h2 h3
  have hP : Nat.card P = 11 := by
    rw [P.card_eq_multiplicity, hn, show (132 : ℕ) = 11 * 12 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    norm_num
  haveI : IsCyclic P := isCyclic_of_prime_card hP
  exact burnside_contra S 11 P (comm_of_subgroup (P : Subgroup S)) (by rw [hc, hP, hn])
    (by rw [hP]; norm_num) (by rw [hP, hn]; norm_num)

lemma no_simple_144 (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hn : Nat.card S = 144) : False := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 S))
  obtain ⟨h1, h2, h3, h4⟩ := sylow_count_facts S hnc 3 (by rw [hn]; norm_num)
  have hc : Nat.card (Sylow 3 S) = 16 := by
    have key : ∀ c < 145, ¬ (c ∣ 144 ∧ c % 3 = 1 ∧ c ≠ 1 ∧ (2 ≤ c → 144 ∣ c.factorial / 2) ∧
      c ≠ 16) := by decide +kernel
    rw [hn] at h1 h4
    by_contra hne
    exact key _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h1)) ⟨h1, h2, h3, h4, hne⟩
  have hP : Nat.card P = 9 := by
    rw [P.card_eq_multiplicity, hn, show (144 : ℕ) = 3 ^ 2 * 16 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    norm_num
  haveI : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [hP]; norm_num)
  exact burnside_contra S 3 P (comm_of_subgroup (P : Subgroup S)) (by rw [hc, hP, hn])
    (by rw [hP]; norm_num) (by rw [hP, hn]; norm_num)

/-- A simple group acting nontrivially on a finite set embeds in its permutation group. -/
lemma card_dvd_factorial (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (X : Type) [Fintype X] [DecidableEq X] [MulAction G X]
    (hnt : ∃ (g : G) (x : X), g • x ≠ x) : Nat.card G ∣ (Fintype.card X).factorial := by
  classical
  let φ : G →* Perm X := MulAction.toPermHom G X
  have hφ : ∀ g x, φ g x = g • x := fun g x => rfl
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker φ.normal_ker with h | h
    · exact h
    · obtain ⟨g, x, hgx⟩ := hnt
      have hg : g ∈ φ.ker := h ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at hg
      exact absurd (by rw [← hφ, hg]; rfl) hgx
  have h1 : Nat.card G = Nat.card φ.range := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  rw [h1, ← Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card _

/-- The conjugation action on Sylow subgroups is nontrivial when there are at least two. -/
lemma sylow_action_nontrivial (S : Type) [Group S] [Finite S] (p : ℕ) [Fact p.Prime]
    (h2 : 2 ≤ Nat.card (Sylow p S)) : ∃ (g : S) (x : Sylow p S), g • x ≠ x := by
  obtain ⟨Q, R, hQR⟩ := (Finite.one_lt_card_iff_nontrivial.mp (by omega) : Nontrivial (Sylow p S))
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S Q R
  exact ⟨g, Q, by rw [hg]; exact fun h => hQR h.symm⟩

/-- Lemma B, as an embedding into the alternating group. -/
lemma embed_alternating (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (X : Type) [Fintype X] [DecidableEq X] [MulAction S X]
    (hnt : ∃ (g : S) (x : X), g • x ≠ x) :
    ∃ f : S →* alternatingGroup X, Function.Injective f := by
  classical
  let φ : S →* Perm X := MulAction.toPermHom S X
  have hφ : ∀ g x, φ g x = g • x := fun g x => rfl
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker φ.normal_ker with h | h
    · exact h
    · obtain ⟨g, x, hgx⟩ := hnt
      have hg : g ∈ φ.ker := h ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at hg
      exact absurd (by rw [← hφ, hg]; rfl) hgx
  let ψ : S →* ℤˣ := Perm.sign.comp φ
  have hψ : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker with h | h
    · exact (not_comm_of_injective_comm S hnc ℤˣ ψ ((MonoidHom.ker_eq_bot_iff ψ).mp h)).elim
    · exact h
  have hmem : ∀ g, φ g ∈ alternatingGroup X := fun g => by
    have hg : g ∈ ψ.ker := hψ ▸ Subgroup.mem_top g
    exact hg
  refine ⟨φ.codRestrict _ hmem, fun a b hab => hinj ?_⟩
  have := congrArg Subtype.val hab
  simpa using this

lemma no_simple_120 (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hn : Nat.card S = 120) : False := by
  classical
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨h1, h2, h3, -⟩ := sylow_count_facts S hnc 5 (by rw [hn]; norm_num)
  have hc : Nat.card (Sylow 5 S) = 6 := by
    have key : ∀ c < 121, c ∣ 120 → c % 5 = 1 → c ≠ 1 → c = 6 := by decide
    rw [hn] at h1
    exact key _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h1)) h1 h2 h3
  letI := Fintype.ofFinite (Sylow 5 S)
  have hX : Fintype.card (Sylow 5 S) = 6 := by rw [← Nat.card_eq_fintype_card, hc]
  obtain ⟨f, hf⟩ := embed_alternating S hnc (Sylow 5 S)
    (sylow_action_nontrivial S 5 (by rw [hc]; norm_num))
  haveI : Nontrivial (Sylow 5 S) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hX]; norm_num)
  haveI : IsSimpleGroup (alternatingGroup (Sylow 5 S)) :=
    alternatingGroup.isSimpleGroup (by rw [hc]; norm_num)
  have hA : Nat.card (alternatingGroup (Sylow 5 S)) = 360 := by
    have h := two_mul_card_alternatingGroup (α := Sylow 5 S)
    rw [Fintype.card_perm, hX, ← Nat.card_eq_fintype_card,
      show Nat.factorial 6 = 720 by decide] at h
    omega
  have hH : Nat.card f.range = 120 := by
    rw [← hn]; exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have hidx : f.range.index = 3 := by
    have := f.range.card_mul_index
    rw [hH, hA] at this
    omega
  letI : Fintype (alternatingGroup (Sylow 5 S) ⧸ f.range) := Fintype.ofFinite _
  have hQ : Fintype.card (alternatingGroup (Sylow 5 S) ⧸ f.range) = 3 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  have hnt2 : ∃ (g : alternatingGroup (Sylow 5 S)) (x : alternatingGroup (Sylow 5 S) ⧸ f.range),
      g • x ≠ x := by
    have hne : f.range ≠ ⊤ := by
      intro h; rw [h, Subgroup.card_top, hA] at hH; omega
    obtain ⟨g, hg⟩ : ∃ g, g ∉ f.range := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun x _ => h x)
    refine ⟨g, (QuotientGroup.mk 1 : alternatingGroup (Sylow 5 S) ⧸ f.range), ?_⟩
    intro h
    apply hg
    have h' : (QuotientGroup.mk g : alternatingGroup (Sylow 5 S) ⧸ f.range) = QuotientGroup.mk 1 := by
      simpa using h
    rw [QuotientGroup.eq] at h'
    simpa using h'
  have := card_dvd_factorial (alternatingGroup (Sylow 5 S)) _ hnt2
  rw [hA, hQ] at this
  norm_num [Nat.factorial] at this

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro S _ _ _ hnc h4 hlo hhi
  have gen := rule_out_by_prime S hnc
  generalize hn : Nat.card S = n at gen h4 hlo hhi
  interval_cases n <;> try omega
  all_goals first
    | (apply gen 2 <;> [norm_num; decide; decide +kernel])
    | (apply gen 3 <;> [norm_num; decide; decide +kernel])
    | (apply gen 5 <;> [norm_num; decide; decide +kernel])
    | (apply gen 7 <;> [norm_num; decide; decide +kernel])
    | (apply gen 11 <;> [norm_num; decide; decide +kernel])
    | (apply gen 13 <;> [norm_num; decide; decide +kernel])
    | (apply gen 17 <;> [norm_num; decide; decide +kernel])
    | (apply gen 19 <;> [norm_num; decide; decide +kernel])
    | (apply gen 23 <;> [norm_num; decide; decide +kernel])
    | (apply gen 29 <;> [norm_num; decide; decide +kernel])
    | (apply gen 31 <;> [norm_num; decide; decide +kernel])
    | (apply gen 37 <;> [norm_num; decide; decide +kernel])
    | (apply gen 41 <;> [norm_num; decide; decide +kernel])
    | skip
  all_goals first
    | exact no_simple_120 S hnc hn
    | exact no_simple_132 S hnc hn
    | exact no_simple_144 S hnc hn
