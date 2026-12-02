import OMAStatements.S_mse_253518

-- Credit: @Oceanswave
/-! Direct proof of `mse-253518`: four-piece quarter-turn dissection of the unit square into the diamond `|x| + |y| ≤ 1`. -/

theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  have hrot : ∀ (i : Fin 4) {x y : ℝ}, (x, y) ∈ OMA.S_mse_253518.rotate i '' OMA.S_mse_253518.lower →
      |x| + |y| ≤ 1 ∧ (x ≠ 0 → y ≠ 0 → i = if 0 < x then (if 0 < y then 0 else 3) else (if 0 < y then 1 else 2)) := by
    rintro i x y ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, heq⟩
    match i, heq with
    | ⟨0, _⟩, heq => rcases Prod.mk.inj (heq : (a, b) = (x, y)) with ⟨rfl, rfl⟩; exact ⟨by rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact h3, fun hx hy => by rw [if_pos (lt_of_le_of_ne h1 hx.symm), if_pos (lt_of_le_of_ne h2 hy.symm)]; rfl⟩
    | ⟨1, _⟩, heq => rcases Prod.mk.inj (heq : (-b, a) = (x, y)) with ⟨rfl, rfl⟩; exact ⟨by rw [abs_neg, abs_of_nonneg h2, abs_of_nonneg h1]; linarith, fun _ hy => by rw [if_neg (by linarith), if_pos (lt_of_le_of_ne h1 hy.symm)]; rfl⟩
    | ⟨2, _⟩, heq => rcases Prod.mk.inj (heq : (-a, -b) = (x, y)) with ⟨rfl, rfl⟩; exact ⟨by rw [abs_neg, abs_neg, abs_of_nonneg h1, abs_of_nonneg h2]; exact h3, fun _ _ => by rw [if_neg (by linarith), if_neg (by linarith)]; rfl⟩
    | ⟨3, _⟩, heq => rcases Prod.mk.inj (heq : (b, -a) = (x, y)) with ⟨rfl, rfl⟩; exact ⟨by rw [abs_neg, abs_of_nonneg h2, abs_of_nonneg h1]; linarith, fun hx _ => by rw [if_pos (lt_of_le_of_ne h2 hx.symm), if_neg (by linarith)]; rfl⟩
    | ⟨_ + 4, hk⟩, _ => omega
  refine ⟨?_, ?_, ?_, fun ⟨x, y⟩ i j hx hy hi hj => ((hrot i hi).2 hx hy).trans ((hrot j hj).2 hx hy).symm⟩
  · ext ⟨x, y⟩; refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ => (le_or_gt (x + y) 1).elim (fun h => Or.inl ⟨h1, h3, h⟩) (fun h => Or.inr ⟨h2, h4, h.le⟩)⟩
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · ext ⟨x, y⟩; refine ⟨fun ⟨h1, h2, h3⟩ => ⟨(1 - x, 1 - y), ⟨by linarith, by linarith, by linarith⟩, Prod.ext (by change 1 - (1 - x) = x; ring) (by change 1 - (1 - y) = y; ring)⟩, ?_⟩
    rintro ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, heq⟩; rcases Prod.mk.inj (heq : (1 - a, 1 - b) = (x, y)) with ⟨rfl, rfl⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y⟩; refine ⟨fun h => ?_, fun ⟨i, hi⟩ => (hrot i hi).1⟩
    change |x| + |y| ≤ 1 at h
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · exact ⟨0, (x, y), ⟨hx, hy, by rwa [abs_of_nonneg hx, abs_of_nonneg hy] at h⟩, rfl⟩
    · exact ⟨3, (-y, x), ⟨by linarith, hx, by rw [abs_of_nonneg hx, abs_of_neg hy] at h; linarith⟩, Prod.ext rfl (neg_neg y)⟩
    · exact ⟨1, (y, -x), ⟨hy, by linarith, by rw [abs_of_neg hx, abs_of_nonneg hy] at h; linarith⟩, Prod.ext (neg_neg x) rfl⟩
    · exact ⟨2, (-x, -y), ⟨by linarith, by linarith, by rw [abs_of_neg hx, abs_of_neg hy] at h; linarith⟩, Prod.ext (neg_neg x) (neg_neg y)⟩
