import OMAStatements.S_arxiv_2203_03273

open OMA.S_arxiv_2203_03273

namespace OMA.X_arxiv_2203_03273

lemma one_closure_is_top (G X : Type) [Group G] [MulAction G X] :
    Subgroup.closure (E G X) = ⊤ ∨ Subgroup.closure (F G X) = ⊤ := by
  classical
  let A := Subgroup.closure (E G X)
  let B := Subgroup.closure (F G X)
  have hc (g : G) : g ∈ A ∨ g ∈ B := by
    by_cases h : ∃ x : X, g • x = x
    · exact Or.inr (Subgroup.subset_closure h)
    · exact Or.inl (Subgroup.subset_closure fun x hx => h ⟨x,hx⟩)
  by_cases ha : A = ⊤
  · exact Or.inl ha
  · have hx : ∃ g, g ∉ A := by
      simpa only [Subgroup.eq_top_iff', not_forall] using ha
    obtain ⟨x, hx⟩ := hx
    have hxb := (hc x).resolve_left hx
    apply Or.inr
    apply (Subgroup.eq_top_iff' B).mpr
    intro g
    rcases hc g with hg | hg
    · have hxg : x * g ∈ B := (hc (x * g)).resolve_left fun h =>
        hx (by simpa using A.mul_mem h (A.inv_mem hg))
      simpa using B.mul_mem (B.inv_mem hxb) hxg
    · exact hg

lemma mem_closure_of_same_orbit (G X : Type) [Group G] [MulAction G X] (g : G) (x : X)
    (h : ∃ f ∈ Subgroup.closure (F G X), g • x = f • x) :
    g ∈ Subgroup.closure (F G X) := by
  obtain ⟨f,hf,he⟩ := h
  have hfix : f⁻¹ * g ∈ F G X := ⟨x, by rw [mul_smul, he, inv_smul_smul]⟩
  simpa using (Subgroup.closure (F G X)).mul_mem hf (Subgroup.subset_closure hfix)

lemma power_fixes {G X : Type} [Group G] [MulAction G X] {g : G} {x : X}
    (hx : g • x = x) (k : ℕ) : g ^ k • x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, hx, ih]

lemma subgroup_of_coprime_powers {G : Type} [Group G] (P : Subgroup G) (g : G) {a b : ℕ}
    (hab : a.Coprime b) (ha : g ^ a ∈ P) (hb : g ^ b ∈ P) : g ∈ P := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  have he : g = (g ^ a) ^ Nat.gcdA a b * (g ^ b) ^ Nat.gcdB a b := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h, zpow_one]
  rw [he]
  exact P.mul_mem (P.zpow_mem ha _) (P.zpow_mem hb _)

lemma fixed_in_primary_closure (G X : Type) [Group G] [Finite G] [MulAction G X]
    (n : ℕ) (g : G) (hn : orderOf g = n) (hg : g ∈ F G X) :
    g ∈ Subgroup.closure {z | z ∈ F G X ∧ IsPrimePow (orderOf z)} := by
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    have hn0 : n ≠ 0 := hn ▸ orderOf_pos g |>.ne'
    by_cases hn1 : n = 1
    · have hg1 := orderOf_eq_one_iff.mp (hn.trans hn1)
      exact hg1 ▸ Subgroup.one_mem _
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn1
    let a := p ^ n.factorization p
    let b := n / a
    have hnab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have had : a ∣ n := Nat.ordProj_dvd n p
    have ha1 : 1 < a := by
      have he := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hpd
      exact Nat.one_lt_pow (by omega) hp.one_lt
    have hb0 : 0 < b := Nat.ordCompl_pos p hn0
    have hbn : b < n := by nlinarith
    have hab : a.Coprime b := (Nat.coprime_ordCompl hp hn0).pow_left _
    have horda : orderOf (g ^ b) = a := by
      dsimp [b]
      rw [← hn]
      exact orderOf_pow_orderOf_div (by simpa [hn] using hn0) (by simpa only [hn] using had)
    have hordb : orderOf (g ^ a) = b := by
      exact (orderOf_pow_of_dvd (by omega : a ≠ 0) (hn.symm ▸ had)).trans (by rw [hn])
    obtain ⟨x,hx⟩ := hg
    apply subgroup_of_coprime_powers _ _ hab
    · exact ih b hbn (g ^ a) hordb ⟨x, power_fixes hx a⟩
    · apply Subgroup.subset_closure
      refine ⟨⟨x, power_fixes hx b⟩, ?_⟩
      rw [horda]
      have he := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hpd
      exact ⟨p, n.factorization p, Nat.prime_iff.mp hp, by omega, rfl⟩

end OMA.X_arxiv_2203_03273

open OMA.X_arxiv_2203_03273

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  refine ⟨one_closure_is_top G X, mem_closure_of_same_orbit G X, ?_⟩
  apply le_antisymm
  · exact (Subgroup.closure_le _).mpr fun g hg => fixed_in_primary_closure G X _ g rfl hg
  · exact Subgroup.closure_mono fun _ hg => hg.1
