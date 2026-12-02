import OMAStatements.S_mo_280610
noncomputable section
namespace OMA.Schur280610


def elementary {n : ℕ} (z : Fin n → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k.toNat, ∏ j ∈ s, z j
  else 0

def columnHeight {n : ℕ} (l : Fin n → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j => i < l j).card

def schur {m : ℕ} (l : Fin (m+1) → ℕ) (z : Fin (m+1) → ℂ) : ℂ :=
  Matrix.det (fun i j : Fin (l 0) =>
    elementary z ((columnHeight l i.val : ℤ) - i.val + j.val))

def exponent {m : ℕ} (l : Fin (m+1) → ℕ) (i : Fin (m+1)) : ℕ :=
  l i + (m - i.val)

def parts : Fin 4 → ℕ := ![1,0,0,0]
def angles : Fin 4 → ℝ := ![0,0,Real.pi,Real.pi]
lemma eval_schur (z : Fin 4 → ℂ) : schur parts z = z 0+z 1+z 2+z 3 := by
  have hc : columnHeight parts 0 = 1 := by decide +kernel
  have hp : (Finset.univ : Finset (Fin 4)).powersetCard 1 =
      {{0},{1},{2},{3}} := by decide +kernel
  unfold schur
  change Matrix.det (fun i j : Fin 1 =>
    elementary z ((columnHeight parts i.val : ℤ)-i.val+j.val)) = _
  erw [Matrix.det_fin_one]
  simp only [Fin.val_zero, hc, Nat.cast_one, sub_zero, add_zero]
  norm_num [elementary, hp]
  have h0 : ({0} : Finset (Fin 4)) ∉ ({{1},{2},{3}} : Finset (Finset (Fin 4))) := by decide +kernel
  have h1 : ({1} : Finset (Fin 4)) ∉ ({{2},{3}} : Finset (Finset (Fin 4))) := by decide +kernel
  have h2 : ({2} : Finset (Fin 4)) ∉ ({{3}} : Finset (Finset (Fin 4))) := by decide +kernel
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp only [Finset.prod_singleton]
  ring
lemma obstruction : ¬ (∀ (m : ℕ) (l : Fin (m+1) → ℕ), Antitone l → l (Fin.last m) = 0 →
      Finset.univ.gcd (exponent l) = 1 →
      ∀ θ : Fin (m+1) → ℝ, (∀ j, θ j ∈ Set.Icc 0 (2 * Real.pi)) →
        (schur l (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) = 0 ↔
          ∃ i : Fin (m+1), i.val + 1 ≤ l i ∧ ∀ k : Fin (m+1),
            θ k = 2 * Real.pi * (k.val + 1 : ℕ) / (exponent l i : ℝ))) := by
  intro h
  have ha : Antitone parts := by
    change ∀ i j : Fin 4, i ≤ j → parts j ≤ parts i
    decide +kernel
  have hgcd : Finset.univ.gcd (exponent parts) = 1 := by
    apply Nat.eq_one_of_dvd_one
    simpa [exponent, parts] using
      (Finset.gcd_dvd (f := exponent parts) (Finset.mem_univ (2 : Fin 4)))
  have hθ : ∀ j : Fin 4, angles j ∈ Set.Icc 0 (2*Real.pi) := by
    intro j
    fin_cases j <;> dsimp [angles] <;> constructor <;> nlinarith [Real.pi_pos]
  have hexp : (fun j : Fin 4 => Complex.exp ((angles j : ℂ)*Complex.I)) =
      ![1,1,-1,-1] := by
    funext j
    fin_cases j <;> simp [angles, Complex.exp_pi_mul_I]
  have hz : schur parts (fun j => Complex.exp ((angles j : ℂ)*Complex.I)) = 0 := by
    rw [hexp, eval_schur]
    change (1:ℂ)+1+(-1)+(-1)=0
    ring
  obtain ⟨i,hi,hθi⟩ := (h 3 parts ha (by decide +kernel) hgcd angles hθ).mp hz
  fin_cases i
  · have he := hθi 0
    norm_num [angles, exponent, parts] at he
    nlinarith [Real.pi_pos]
  all_goals norm_num [parts] at hi
end OMA.Schur280610
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280610.main) := by
  exact OMA.Schur280610.obstruction
