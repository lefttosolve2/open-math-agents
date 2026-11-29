import OMAReductions.R_Erdos422_erdos_422_R1

/-! Proof of H1. -/

theorem OMA.solution : OMA.R_Erdos422_erdos_422_R1.H1 := by
  intro h2 f hf
  rcases hf with ⟨hf1, hf2, hrec⟩
  let g : ℕ → ℕ := fun n => if h : 0 < n then (f ⟨n, h⟩ : ℕ) else 0
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by
    simp only [g, Nat.one_pos, dite_true]
    exact congrArg Subtype.val hf1
  have hg2 : g 2 = 1 := by
    simp only [g, show (0 : ℕ) < 2 by omega, dite_true]
    exact congrArg Subtype.val hf2
  have hgpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ g n := by
    intro n hn
    have h0 : 0 < n := by omega
    simp only [g, h0, dite_true]
    exact (f ⟨n, h0⟩).pos
  have hgrec : ∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2)) := by
    intro n hn
    let np : ℕ+ := ⟨n, by omega⟩
    have hgt2 : (2 : ℕ+) < np := by exact_mod_cast (show 2 < n by omega)
    obtain ⟨hlt1, hlt2, heq⟩ := hrec np hgt2
    have hsub1 : (np - 1 : ℕ+) = ⟨n - 1, by omega⟩ := by
      apply PNat.eq
      rw [PNat.sub_coe]
      change (if (1 : ℕ) < n then n - 1 else 1) = n - 1
      rw [if_pos (by omega)]
    have hsub2 : (np - 2 : ℕ+) = ⟨n - 2, by omega⟩ := by
      apply PNat.eq
      rw [PNat.sub_coe]
      change (if (2 : ℕ) < n then n - 2 else 1) = n - 2
      rw [if_pos (by omega)]
    have h1 : g (n - 1) = (f (np - 1) : ℕ) := by
      simp [g, show 0 < n - 1 by omega, hsub1]
    have h2' : g (n - 2) = (f (np - 2) : ℕ) := by
      simp [g, show 0 < n - 2 by omega, hsub2]
    have hlt1' : g (n - 1) < n := by rw [h1]; exact hlt1
    have hlt2' : g (n - 2) < n := by rw [h2']; exact hlt2
    have hsub_f1 : (np - f (np - 1) : ℕ+) = ⟨n - g (n - 1), by omega⟩ := by
      apply PNat.eq
      rw [PNat.sub_coe, if_pos hlt1]
      change n - (f (np - 1) : ℕ) = n - g (n - 1)
      rw [h1]
    have hsub_f2 : (np - f (np - 2) : ℕ+) = ⟨n - g (n - 2), by omega⟩ := by
      apply PNat.eq
      rw [PNat.sub_coe, if_pos hlt2]
      change n - (f (np - 2) : ℕ) = n - g (n - 2)
      rw [h2']
    refine ⟨hlt1', hlt2', ?_⟩
    have hgn : g n = (f np : ℕ) := by exact dif_pos (by omega)
    have hga : g (n - g (n - 1)) = (f (np - f (np - 1)) : ℕ) := by
      have hpos : 0 < n - g (n - 1) := by omega
      have hstep : g (n - g (n - 1)) = (f ⟨n - g (n - 1), hpos⟩ : ℕ) := dif_pos hpos
      rw [hstep, ← hsub_f1]
    have hgb : g (n - g (n - 2)) = (f (np - f (np - 2)) : ℕ) := by
      have hpos : 0 < n - g (n - 2) := by omega
      have hstep : g (n - g (n - 2)) = (f ⟨n - g (n - 2), hpos⟩ : ℕ) := dif_pos hpos
      rw [hstep, ← hsub_f2]
    rw [hgn, hga, hgb]
    have heq_val : (f np : ℕ) = ((f (np - f (np - 1)) + f (np - f (np - 2)) : ℕ+) : ℕ) :=
      congrArg Subtype.val heq
    simpa [PNat.add_coe] using heq_val
  have hunb := h2 g hg0 hg1 hg2 hgpos hgrec
  intro hfin
  let S : Finset ℕ+ := hfin.toFinset
  let N : ℕ := S.sup (fun x => (x : ℕ))
  obtain ⟨m, hmN, hm_omit⟩ := hunb N
  have hm_pos : 0 < m := by omega
  let mp : ℕ+ := ⟨m, hm_pos⟩
  have hmp_mem : mp ∈ {n : ℕ+ | ∀ x : ℕ+, f x ≠ n} := by
    intro x hfx
    have hgx : g (x : ℕ) = m := by
      simp only [g, x.pos, dite_true]
      exact congrArg Subtype.val hfx
    exact hm_omit (x : ℕ) x.pos hgx
  have hmp_inS : mp ∈ S := hfin.mem_toFinset.mpr hmp_mem
  have hle : (mp : ℕ) ≤ N := Finset.le_sup (f := fun x : ℕ+ => (x : ℕ)) hmp_inS
  change m ≤ N at hle
  omega
