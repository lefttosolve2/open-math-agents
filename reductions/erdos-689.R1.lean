import OMAStatements.S_erdos_689

-- Formalization by Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
-- Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain.

/-!
# Erdős 689, level-1 reduction (thin main)

H1 is the Palomar construction: PNT in progressions, the uniform robust edge lower bound and the
two-form degree bound imply the eventual double cover. `M` and `R` stand for the manuscript edge
predicate and the robust-residue predicate; each is pinned down by its `↔` premise.
-/
namespace OMA.R_erdos_689_R1

/-- The construction: (PNT-AP) → (edge lower bound) → (degree bound) → eventual double cover. -/
def H1 : Prop := by
  classical exact (
  ∀ (M : Finset ℕ → (ℕ → ℕ) → ℕ → ℝ → ℝ → ℕ × ℕ × ℕ → Prop) (R : Finset ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop),
  (∀ S b n τ l e, M S b n τ l e ↔ e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧ 2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
    (S.filter fun s => b s ≡ 2 * e.1 [MOD s]).card = 0 ∧ (S.filter fun s => b s ≡ 2 * e.2.1 [MOD s]).card = 0 ∧
    τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + l) * n ∧ (∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.1 = d * q) ∧
    ∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.2.1 = 2 * d * q) →
  (∀ S b J r, R S b J r ↔
    Nat.Coprime r (∏ s ∈ S, s) ∧ ∀ j ∈ Finset.Icc 1 J, 2 ≤ (S.filter fun s => b s ≡ j * r [MOD s]).card) →
  (∀ (q r : ℕ), 0 < q → Nat.Coprime r q →
    Filter.Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter fun p => p.Prime ∧ p % q = r % q).card : ℝ) /
      ((n : ℝ) / Real.log n)) Filter.atTop (nhds (1 / (q.totient : ℝ)))) →
  (∃ c : ℝ, 0 < c ∧ ∀ (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) (τ l : ℝ),
    (∀ s ∈ S, s.Prime ∧ 3 < s ∧ J < s ∧ b s % s ≠ 0) → 0 < τ → 0 < l → τ + l < 1 / 10 →
    ∀ᶠ n : ℕ in Filter.atTop, c * ((((Finset.range (∏ s ∈ S, s)).filter (R S b J)).card : ℝ) /
      (((∏ s ∈ S, s).totient : ℕ) : ℝ)) * l * (n : ℝ) ^ 2 / Real.log n ^ 3 ≤
      ((((Finset.Icc 1 n).product ((Finset.Icc 1 n).product (Finset.Icc 1 n))).filter
        fun e => M S b n τ l e ∧ R S b J e.2.2).card : ℝ)) →
  (∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (b : ℕ → ℕ) (τ l : ℝ),
    (∀ s ∈ S, s.Prime ∧ 3 < s ∧ b s % s ≠ 0) → 0 < τ → 0 < l → τ + l < 1 / 10 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ E : Finset (ℕ × ℕ × ℕ), (∀ e ∈ E, M S b n τ l e) →
      (∀ x : ℕ, ((E.filter fun e => e.1 = x).card : ℝ) ≤ C * n / Real.log n ^ 2) ∧
      (∀ y : ℕ, ((E.filter fun e => e.2.1 = y).card : ℝ) ≤ C * n / Real.log n ^ 2) ∧
      ∀ z : ℕ, ((E.filter fun e => e.2.2 = z).card : ℝ) ≤ C * n / Real.log n ^ 2) →
  ∀ᶠ n : ℕ in Filter.atTop, ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 n,
    2 ≤ ((Finset.Icc 1 n).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card)

/-- PNT in a fixed reduced progression, prime-counting form. -/
def H2 : Prop :=
  ∀ (q r : ℕ), 0 < q → Nat.Coprime r q →
    Filter.Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter fun p => p.Prime ∧ p % q = r % q).card : ℝ) /
      ((n : ℝ) / Real.log n)) Filter.atTop (nhds (1 / (q.totient : ℝ)))

/-- Uniform robust edge lower bound (for the edge predicate `M` and the robust-residue predicate `R`). -/
def H3 : Prop := by
  classical exact (
  ∀ (M : Finset ℕ → (ℕ → ℕ) → ℕ → ℝ → ℝ → ℕ × ℕ × ℕ → Prop) (R : Finset ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop),
  (∀ S b n τ l e, M S b n τ l e ↔ e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧ 2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
    (S.filter fun s => b s ≡ 2 * e.1 [MOD s]).card = 0 ∧ (S.filter fun s => b s ≡ 2 * e.2.1 [MOD s]).card = 0 ∧
    τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + l) * n ∧ (∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.1 = d * q) ∧
    ∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.2.1 = 2 * d * q) →
  (∀ S b J r, R S b J r ↔
    Nat.Coprime r (∏ s ∈ S, s) ∧ ∀ j ∈ Finset.Icc 1 J, 2 ≤ (S.filter fun s => b s ≡ j * r [MOD s]).card) →
  ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) (τ l : ℝ),
    (∀ s ∈ S, s.Prime ∧ 3 < s ∧ J < s ∧ b s % s ≠ 0) → 0 < τ → 0 < l → τ + l < 1 / 10 →
    ∀ᶠ n : ℕ in Filter.atTop, c * ((((Finset.range (∏ s ∈ S, s)).filter (R S b J)).card : ℝ) /
      (((∏ s ∈ S, s).totient : ℕ) : ℝ)) * l * (n : ℝ) ^ 2 / Real.log n ^ 3 ≤
      ((((Finset.Icc 1 n).product ((Finset.Icc 1 n).product (Finset.Icc 1 n))).filter
        fun e => M S b n τ l e ∧ R S b J e.2.2).card : ℝ))

/-- Uniform two-form degree bound (Selberg sieve) for every edge set inside the edge predicate `M`. -/
def H4 : Prop :=
  ∀ M : Finset ℕ → (ℕ → ℕ) → ℕ → ℝ → ℝ → ℕ × ℕ × ℕ → Prop,
  (∀ S b n τ l e, M S b n τ l e ↔ e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧ 2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
    (S.filter fun s => b s ≡ 2 * e.1 [MOD s]).card = 0 ∧ (S.filter fun s => b s ≡ 2 * e.2.1 [MOD s]).card = 0 ∧
    τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + l) * n ∧ (∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.1 = d * q) ∧
    ∃ d q : ℕ, d ∣ ∏ s ∈ S, s ∧ q.Prime ∧ e.2.1 = 2 * d * q) →
  ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (b : ℕ → ℕ) (τ l : ℝ),
    (∀ s ∈ S, s.Prime ∧ 3 < s ∧ b s % s ≠ 0) → 0 < τ → 0 < l → τ + l < 1 / 10 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ E : Finset (ℕ × ℕ × ℕ), (∀ e ∈ E, M S b n τ l e) →
      (∀ x : ℕ, ((E.filter fun e => e.1 = x).card : ℝ) ≤ C * n / Real.log n ^ 2) ∧
      (∀ y : ℕ, ((E.filter fun e => e.2.1 = y).card : ℝ) ≤ C * n / Real.log n ^ 2) ∧
      ∀ z : ℕ, ((E.filter fun e => e.2.2 = z).card : ℝ) ≤ C * n / Real.log n ^ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_689.main := by
  intro hC h1 h2 h3
  have hP := hC _ _ (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) h1
    (h2 _ _ (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)) (h3 _ (fun _ _ _ _ _ _ => Iff.rfl))
  filter_upwards [hP] with n hn
  obtain ⟨a, ha⟩ := hn
  unfold OMA.S_erdos_689.TwoCoveringResidues
  refine ⟨fun p => ((a p : ℕ) : ZMod p), fun m hm => (ha m hm).trans (Finset.card_le_card ?_)⟩
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
  obtain ⟨⟨-, hpn⟩, hpp, hmod⟩ := hp
  exact ⟨by omega, hpp, (ZMod.natCast_eq_natCast_iff m (a p) p).2 hmod.symm⟩

end OMA.R_erdos_689_R1
