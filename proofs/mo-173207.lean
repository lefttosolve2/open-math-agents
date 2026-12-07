import OMAStatements.S_mo_173207

open OMA.S_mo_173207

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173207.main) := by
  intro hmain
  let A : Disk := (0, 0)
  let B : Disk := (1, 0)
  have hAB : A ≠ B := by
    intro h
    have h1 : ((A.1 : I) : ℝ) = ((B.1 : I) : ℝ) := congrArg (fun p : Disk => (p.1 : ℝ)) h
    norm_num [A, B] at h1
  have hA : OnBoundary A := Or.inl rfl
  have hB : OnBoundary B := Or.inr (Or.inl rfl)
  let f : C(I, Disk) := ⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩
  have hmem : ∀ t : I, (t : ℝ) * (1 - (t : ℝ)) ∈ unitInterval := fun t =>
    ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  let g : C(I, Disk) :=
    ⟨fun t => (t, ⟨(t : ℝ) * (1 - (t : ℝ)), hmem t⟩),
      continuous_id.prodMk
        ((continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).subtype_mk hmem)⟩
  have hf_inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hg_inj : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have hf0 : f 0 = A := rfl
  have hf1 : f 1 = B := rfl
  have hg0 : g 0 = A := Prod.ext rfl (Subtype.ext (by norm_num [g, A]))
  have hg1 : g 1 = B := Prod.ext rfl (Subtype.ext (by norm_num [g, B]))
  obtain ⟨H, _, _, hbdry, hrange⟩ := hmain A B hAB hA hB f g hf_inj hg_inj hf0 hf1 hg0 hg1
  let half : I := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have hp : g half ∈ H 1 '' Set.range f := by
    rw [hrange]
    exact ⟨half, rfl⟩
  rcases hp with ⟨x, ⟨t, rfl⟩, hx⟩
  have hft_bdry : OnBoundary (f t) := Or.inr (Or.inr (Or.inl rfl))
  rw [hbdry 1 (f t) hft_bdry] at hx
  have h2 : (((f t).2 : I) : ℝ) = (((g half).2 : I) : ℝ) :=
    congrArg (fun p : Disk => (p.2 : ℝ)) hx
  change (0 : ℝ) = (1 / 2 : ℝ) * (1 - 1 / 2) at h2
  norm_num at h2
