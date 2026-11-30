import OMAStatements.S_arxiv_2203_03273
import Mathlib

-- The three group-action lemmas of arXiv:2203.03273 (torus quotients). (1) G = E ∪ F ⊆ E' ∪ F', and a
-- group is not the union of two proper subgroups. (2) g x = f x with f ∈ F' gives f⁻¹ g ∈ F ⊆ F'.
-- (3) By strong induction on the order n of g ∈ F: if n is not a prime power, n = a b with a, b > 1
-- coprime, g = (g^a)^u (g^b)^v by Bezout, and g^a, g^b have smaller orders and fix the same point.

namespace OMA.Proof_arxiv_2203_03273

open OMA.S_arxiv_2203_03273

variable {G X : Type} [Group G] [Finite G] [MulAction G X]

lemma part1 : Subgroup.closure (E G X) = ⊤ ∨ Subgroup.closure (F G X) = ⊤ := by
  rw [Subgroup.eq_top_iff', Subgroup.eq_top_iff']
  by_contra hcon
  rw [not_or, not_forall, not_forall] at hcon
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
  have haF : a ∈ Subgroup.closure (F G X) := by
    apply Subgroup.subset_closure
    by_contra h
    apply ha
    apply Subgroup.subset_closure
    intro x hx
    exact h ⟨x, hx⟩
  have hbE : b ∈ Subgroup.closure (E G X) := by
    apply Subgroup.subset_closure
    intro x hx
    exact hb (Subgroup.subset_closure ⟨x, hx⟩)
  by_cases hab : ∃ x : X, (a * b) • x = x
  · apply hb
    have : a * b ∈ Subgroup.closure (F G X) := Subgroup.subset_closure hab
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ haF) this
    simpa using this
  · apply ha
    have : a * b ∈ Subgroup.closure (E G X) :=
      Subgroup.subset_closure (fun x hx => hab ⟨x, hx⟩)
    have := Subgroup.mul_mem _ this (Subgroup.inv_mem _ hbE)
    simpa using this

omit [Finite G] in
lemma part2 (g : G) (x : X) (h : ∃ f ∈ Subgroup.closure (F G X), g • x = f • x) :
    g ∈ Subgroup.closure (F G X) := by
  obtain ⟨f, hf, hgf⟩ := h
  have hfix : (f⁻¹ * g) • x = x := by rw [mul_smul, hgf, inv_smul_smul]
  have h1 : f⁻¹ * g ∈ Subgroup.closure (F G X) := Subgroup.subset_closure ⟨x, hfix⟩
  have := Subgroup.mul_mem _ hf h1
  simpa using this

lemma part3_aux (x : X) : ∀ n, ∀ g : G, orderOf g = n → g • x = x →
    g ∈ Subgroup.closure {g : G | g ∈ F G X ∧ IsPrimePow (orderOf g)} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hgx
  have hpos : 0 < orderOf g := orderOf_pos g
  by_cases hpp : IsPrimePow (orderOf g)
  · exact Subgroup.subset_closure ⟨⟨x, hgx⟩, hpp⟩
  rcases Nat.lt_or_ge (orderOf g) 2 with h1 | h1
  · have : orderOf g = 1 := by omega
    rw [orderOf_eq_one_iff] at this
    rw [this]; exact Subgroup.one_mem _
  -- split the order into two coprime factors > 1
  rw [hn] at hpos hpp h1
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = p ^ n.factorization p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = n / a := ⟨_, rfl⟩
  have hab : a * b = n := by rw [hb, ha]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime a b := by
    rw [hb, ha]; exact (Nat.coprime_ordCompl hp (by omega)).pow_left _
  have hfa : 0 < n.factorization p :=
    hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  have ha1 : 1 < a := by rw [ha]; exact Nat.one_lt_pow hfa.ne' hp.one_lt
  have hb1 : 1 < b := by
    rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · exfalso
      interval_cases b
      · rw [mul_zero] at hab; omega
      · rw [mul_one] at hab
        exact hpp (hab ▸ ha ▸ hp.isPrimePow.pow hfa.ne')
    · exact hb2
  have hda : a ∣ orderOf g := by rw [hn, ← hab]; exact dvd_mul_right a b
  have hdb : b ∣ orderOf g := by rw [hn, ← hab]; exact dvd_mul_left b a
  have ho1 : orderOf (g ^ a) = b := by
    rw [orderOf_pow_of_dvd (by omega) hda, hn, ← hab, Nat.mul_div_cancel_left _ (by omega)]
  have ho2 : orderOf (g ^ b) = a := by
    rw [orderOf_pow_of_dvd (by omega) hdb, hn, ← hab, Nat.mul_div_cancel _ (by omega)]
  have hfix : ∀ k : ℕ, (g ^ k) • x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ, mul_smul, hgx, ihk]
  have m1 := ih b (by rw [← hab]; nlinarith) (g ^ a) ho1 (hfix a)
  have m2 := ih a (by rw [← hab]; nlinarith) (g ^ b) ho2 (hfix b)
  have hbez : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
    have := Nat.gcd_eq_gcd_ab a b
    rw [hcop] at this
    exact_mod_cast this
  have e : g = (g ^ a) ^ Nat.gcdA a b * (g ^ b) ^ Nat.gcdB a b := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ m1 _) (Subgroup.zpow_mem _ m2 _)

theorem main_proof : ∀ (G X : Type) [Group G] [Finite G] [MulAction G X],
    (Subgroup.closure (E G X) = ⊤ ∨ Subgroup.closure (F G X) = ⊤) ∧
    (∀ (g : G) (x : X), (∃ f ∈ Subgroup.closure (F G X), g • x = f • x) →
      g ∈ Subgroup.closure (F G X)) ∧
    Subgroup.closure (F G X) = Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)} := by
  intro G X _ _ _
  refine ⟨part1, part2, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]
    rintro g ⟨x, hx⟩
    exact part3_aux x _ g rfl hx
  · exact Subgroup.closure_mono fun g hg => hg.1

end OMA.Proof_arxiv_2203_03273

open OMA.Proof_arxiv_2203_03273 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := main_proof
