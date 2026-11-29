import OMAStatements.S_mo_176951

open OMA.S_mo_176951

theorem OMA.solution : type_of% @OMA.S_mo_176951.main := by
  classical
  intro k B C hk _ _ b hb hsmall
  have memBox (d : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) :
      A ∈ box k d ↔ ∀ i j, |A i j| ≤ (d : ℤ) := by
    constructor
    · intro h i j
      exact abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h i) j))
    · intro h
      exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_Icc.mpr (abs_le.mp (h i j))
  have cardBox (d : ℕ) : (box k d).card = (2*d+1)^(k*k) := by
    have e : ((d : ℤ) + 1 - -(d : ℤ)).toNat = 2*d+1 := by omega
    let s := Finset.Icc (-(d : ℤ)) (d : ℤ)
    let rows := Fintype.piFinset (fun _ : Fin k => s)
    calc
      _ = rows.card ^ k := Fintype.card_piFinset_const rows k
      _ = (s.card ^ k) ^ k := by rw [show rows.card = s.card ^ k from Fintype.card_piFinset_const s k]
      _ = _ := by simp only [s, Int.card_Icc, e, pow_mul]
  have excluded {A : Matrix (Fin k) (Fin k) ℤ} (hA : A ∈ box k b) :
      |A.det| ≤ (C : ℤ) := by
    have entries := (memBox b A).mp hA
    rw [Matrix.det_apply]
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin k), (b : ℤ)^k := by
        apply Finset.sum_le_sum
        intro σ _
        have sign : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Units.smul_def, smul_eq_mul, abs_mul, sign, one_mul, Finset.abs_prod]
        simpa using Finset.prod_le_prod (s := Finset.univ)
          (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => entries (σ i) i)
      _ = (k.factorial : ℤ) * (b : ℤ)^k := by simp [Fintype.card_perm]
      _ ≤ _ := by exact_mod_cast hsmall
  let X := (box k B).filter fun A => (C : ℤ) < A.det
  let r : Fin k := ⟨0,hk⟩
  let flip (A : Matrix (Fin k) (Fin k) ℤ) := A.updateRow r (-(A r))
  have fd (A) : (flip A).det = -A.det := by
    simpa [flip] using Matrix.det_updateRow_smul A r (-1 : ℤ) (A r)
  have ff (A) : flip (flip A) = A := by
    ext i j
    by_cases e : i = r <;> simp [flip, Matrix.updateRow, Function.update, e]
  have fb (A) (h : A ∈ box k B) : flip A ∈ box k B := by
    apply (memBox B _).mpr
    intro i j
    by_cases e : i = r
    · subst i; simpa [flip] using (memBox B A).mp h r j
    · simpa [flip, Matrix.updateRow, Function.update, e] using (memBox B A).mp h i j
  have dj : Disjoint X (X.image flip) := by
    refine Finset.disjoint_left.mpr ?_
    intro A h1 h2
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp h2
    have hD' := (Finset.mem_filter.mp hD).2
    have h1' := (Finset.mem_filter.mp h1).2
    rw [fd] at h1'
    omega
  have sub : X ∪ X.image flip ⊆ box k B \ box k b := by
    intro A hA
    rcases Finset.mem_union.mp hA with hx | hy
    · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨h₁, fun h => (not_lt_of_ge (le_abs_self _ |>.trans (excluded h))) h₂⟩
    · obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hD
      refine Finset.mem_sdiff.mpr ⟨fb D h₁, ?_⟩
      intro hx
      have z := excluded hx
      rw [fd, abs_neg] at z
      exact (not_lt_of_ge ((le_abs_self _).trans z)) h₂
  have nested : box k b ⊆ box k B := fun A ha =>
    (memBox B A).mpr fun i j => ((memBox b A).mp ha i j).trans (by exact_mod_cast hb)
  have finj : Function.Injective flip := Function.LeftInverse.injective ff
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ finj,
    Finset.card_sdiff_of_subset nested, cardBox, cardBox] at bound
  simpa [two_mul, X] using bound
