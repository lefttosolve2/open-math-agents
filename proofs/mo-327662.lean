import OMAStatements.S_mo_327662

open Filter MeasureTheory
open scoped ENNReal Topology
open OMA.S_mo_327662

private def defaultTags {a b : ℝ} (P : Partition a b) : P.Tags :=
  fun i =>
    ⟨P.endpoint i.castSucc,
      le_rfl,
      le_of_lt (P.increasing (show i.castSucc < i.succ from Fin.castSucc_lt_succ))⟩

private lemma tendsto_two_mul_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun a ha => by omega⟩

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun a ha => by omega⟩

private lemma even_two_mul_nat (k : ℕ) : Even (2 * k) := by
  use k
  omega

private lemma not_even_two_mul_add_one_nat (k : ℕ) : ¬ Even (2 * k + 1) := by
  rintro ⟨c, hc⟩
  omega

private lemma common_limit_of_all_converge
    {α : Type*} [TopologicalSpace α] [T2Space α]
    {T : ℕ → Type*} (hne : ∀ n, Nonempty (T n))
    (Y : (n : ℕ) → T n → α)
    (h : ∀ tags : (n : ℕ) → T n, ∃ I, Tendsto (fun n => Y n (tags n)) atTop (𝓝 I)) :
    ∃ I, ∀ tags : (n : ℕ) → T n, Tendsto (fun n => Y n (tags n)) atTop (𝓝 I) := by
  classical
  let tags0 : (n : ℕ) → T n := fun n => Classical.choice (hne n)
  obtain ⟨I, hI⟩ := h tags0
  refine ⟨I, ?_⟩
  intro tags
  obtain ⟨J, hJ⟩ := h tags
  let u : (n : ℕ) → T n := fun n => if Even n then tags0 n else tags n
  obtain ⟨K, hK⟩ := h u
  have hKeven : Tendsto (fun k : ℕ => Y (2 * k) (u (2 * k))) atTop (𝓝 K) := by
    have hh := hK.comp tendsto_two_mul_atTop
    exact hh
  have hIeven : Tendsto (fun k : ℕ => Y (2 * k) (u (2 * k))) atTop (𝓝 I) := by
    have hcomp : Tendsto (fun k : ℕ => Y (2 * k) (tags0 (2 * k))) atTop (𝓝 I) := by
      have hh := hI.comp tendsto_two_mul_atTop
      exact hh
    have hEq : (fun k : ℕ => Y (2 * k) (u (2 * k))) =
        (fun k : ℕ => Y (2 * k) (tags0 (2 * k))) := by
      funext k
      dsimp only [u]
      rw [if_pos (even_two_mul_nat k)]
    rw [hEq]
    exact hcomp
  have hKI : K = I := tendsto_nhds_unique hKeven hIeven
  have hKodd : Tendsto (fun k : ℕ => Y (2 * k + 1) (u (2 * k + 1))) atTop (𝓝 K) := by
    have hh := hK.comp tendsto_two_mul_add_one_atTop
    exact hh
  have hJodd : Tendsto (fun k : ℕ => Y (2 * k + 1) (u (2 * k + 1))) atTop (𝓝 J) := by
    have hcomp : Tendsto (fun k : ℕ => Y (2 * k + 1) (tags (2 * k + 1))) atTop (𝓝 J) := by
      have hh := hJ.comp tendsto_two_mul_add_one_atTop
      exact hh
    have hEq : (fun k : ℕ => Y (2 * k + 1) (u (2 * k + 1))) =
        (fun k : ℕ => Y (2 * k + 1) (tags (2 * k + 1))) := by
      funext k
      dsimp only [u]
      rw [if_neg (not_even_two_mul_add_one_nat k)]
    rw [hEq]
    exact hcomp
  have hKJ : K = J := tendsto_nhds_unique hKodd hJodd
  have hJI : J = I := by
    calc
      J = K := hKJ.symm
      _ = I := hKI
  rw [hJI] at hJ
  exact hJ

theorem OMA.solution : type_of% @OMA.S_mo_327662.main := by
  intro Ω mΩ μ hμ p hpFact hp a b X P hmesh h
  classical
  have hne : ∀ n, Nonempty ((P n).Tags) := fun n => ⟨defaultTags (P n)⟩
  obtain ⟨I, hI⟩ := common_limit_of_all_converge
    (α := Lp ℝ p μ) (T := fun n => (P n).Tags) hne
    (fun n tags => riemannSum X (P n) tags) h
  exact ⟨I, hI⟩
