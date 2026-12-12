import OMAStatements.S_mo_278816
import Mathlib

-- Credit: @pankajarm

lemma x186w2_euniq (K : Type) [CommRing K]
    (h2 : ∀ x : K, (2 : K) * x = 0 → x = 0) (h3 : ∀ x : K, (3 : K) * x = 0 → x = 0)
    (E' : K × (K × K) × K → K × (K × K) × K)
    (hadd : ∀ u v : K × (K × K) × K, E' (u.1 + v.1, (u.2.1.1 + v.2.1.1, u.2.1.2 + v.2.1.2), u.2.2 + v.2.2)
      = ((E' u).1 + (E' v).1, ((E' u).2.1.1 + (E' v).2.1.1, (E' u).2.1.2 + (E' v).2.1.2), (E' u).2.2 + (E' v).2.2))
    (hsmul : ∀ (c : K) (v : K × (K × K) × K), E' (c * v.1, (c * v.2.1.1, c * v.2.1.2), c * v.2.2)
      = (c * (E' v).1, (c * (E' v).2.1.1, c * (E' v).2.1.2), c * (E' v).2.2))
    (hH : ∀ v : K × (K × K) × K,
      (((E' v).1 - (E' (v.1, (0, 0), -v.2.2)).1,
        ((0 : K) - (E' (v.1, (0, 0), -v.2.2)).2.1.1, (0 : K) - (E' (v.1, (0, 0), -v.2.2)).2.1.2),
        -(E' v).2.2 - (E' (v.1, (0, 0), -v.2.2)).2.2) : K × (K × K) × K)
      = (2 * (E' v).1, (2 * (E' v).2.1.1, 2 * (E' v).2.1.2), 2 * (E' v).2.2))
    (hF : ∀ v : K × (K × K) × K,
      (((E' (0, (0, 0), v.1)).1 - 0, ((E' (0, (0, 0), v.1)).2.1.1 - 0, (E' (0, (0, 0), v.1)).2.1.2 - 0),
        (E' (0, (0, 0), v.1)).2.2 - (E' v).1) : K × (K × K) × K) = (v.1, (0, 0), -v.2.2)) :
    ∀ v, E' v = (v.2.2, (0, 0), 0) := by
  have h4 : ∀ x : K, (4 : K) * x = 0 → x = 0 := by
    intro x hx; apply h2; apply h2; rw [← hx]; ring
  have hz : E' (0, (0, 0), 0) = (0, (0, 0), 0) := by
    have := hsmul 0 (0, (0, 0), 0); simpa using this
  have hneg : ∀ v : K × (K × K) × K, E' (-v.1, (-v.2.1.1, -v.2.1.2), -v.2.2)
      = (-(E' v).1, (-(E' v).2.1.1, -(E' v).2.1.2), -(E' v).2.2) := by
    intro v; have := hsmul (-1) v; simpa using this
  -- e_a
  have ha : E' (1, (0, 0), 0) = (0, (0, 0), 0) := by
    have := hH (1, (0, 0), 0)
    simp only [neg_zero] at this
    rcases hE : E' (1, (0, 0), 0) with ⟨p, ⟨q, r⟩, s⟩
    rw [hE] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨e1, ⟨e2, e3⟩, e4⟩ := this
    refine Prod.ext (h2 p (by linear_combination -e1)) (Prod.ext (Prod.ext ?_ ?_) (h4 s (by linear_combination -e4)))
    · exact h3 q (by linear_combination -e2)
    · exact h3 r (by linear_combination -e3)
  have hb : E' (0, (1, 0), 0) = (0, (0, 0), 0) := by
    have := hH (0, (1, 0), 0)
    simp only [neg_zero, hz] at this
    rcases hE : E' (0, (1, 0), 0) with ⟨p, ⟨q, r⟩, s⟩
    rw [hE] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨e1, ⟨e2, e3⟩, e4⟩ := this
    refine Prod.ext (by linear_combination -e1) (Prod.ext (Prod.ext ?_ ?_) (h3 s (by linear_combination -e4)))
    · exact h2 q (by linear_combination -e2)
    · exact h2 r (by linear_combination -e3)
  have hc : E' (0, (0, 1), 0) = (0, (0, 0), 0) := by
    have := hH (0, (0, 1), 0)
    simp only [neg_zero, hz] at this
    rcases hE : E' (0, (0, 1), 0) with ⟨p, ⟨q, r⟩, s⟩
    rw [hE] at this
    simp only [Prod.mk.injEq] at this
    obtain ⟨e1, ⟨e2, e3⟩, e4⟩ := this
    refine Prod.ext (by linear_combination -e1) (Prod.ext (Prod.ext ?_ ?_) (h3 s (by linear_combination -e4)))
    · exact h2 q (by linear_combination -e2)
    · exact h2 r (by linear_combination -e3)
  have hd : E' (0, (0, 0), 1) = (1, (0, 0), 0) := by
    have := hH (0, (0, 0), 1)
    have hn := hneg (0, (0, 0), 1)
    simp only [neg_zero] at this hn
    rw [hn] at this
    have hf := hF (0, (0, 0), 1)
    simp only [neg_zero, hz] at hf
    rcases hE : E' (0, (0, 0), 1) with ⟨p, ⟨q, r⟩, s⟩
    rw [hE] at this hf
    simp only [Prod.mk.injEq] at this hf
    obtain ⟨e1, ⟨e2, e3⟩, e4⟩ := this
    obtain ⟨f1, ⟨f2, f3⟩, f4⟩ := hf
    refine Prod.ext (by linear_combination -f4) (Prod.ext (Prod.ext ?_ ?_) (h2 s (by linear_combination -e4)))
    · linear_combination -e2
    · linear_combination -e3
  intro v
  obtain ⟨a, ⟨b, c⟩, d⟩ := v
  have hv : ((a, (b, c), d) : K × (K × K) × K) =
      ((a * 1 + (b * 0 + (c * 0 + d * 0))), ((a * 0 + (b * 1 + (c * 0 + d * 0))),
        (a * 0 + (b * 0 + (c * 1 + d * 0)))), (a * 0 + (b * 0 + (c * 0 + d * 1)))) := by simp
  rw [hv]
  have k1 := hadd (a * 1, (a * 0, a * 0), a * 0)
    ((b * 0 + (c * 0 + d * 0)), ((b * 1 + (c * 0 + d * 0)), (b * 0 + (c * 1 + d * 0))), (b * 0 + (c * 0 + d * 1)))
  have k2 := hadd (b * 0, (b * 1, b * 0), b * 0)
    ((c * 0 + d * 0), ((c * 0 + d * 0), (c * 1 + d * 0)), (c * 0 + d * 1))
  have k3 := hadd (c * 0, (c * 0, c * 1), c * 0) (d * 0, (d * 0, d * 0), d * 1)
  simp only at k1 k2 k3
  rw [k1, k2, k3, hsmul a (1, (0, 0), 0), hsmul b (0, (1, 0), 0), hsmul c (0, (0, 1), 0),
    hsmul d (0, (0, 0), 1), ha, hb, hc, hd]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ hdom
    refine ⟨?_, ?_, ?_⟩
    · intro x y; constructor
      · intro h; rcases hdom x y h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h) <;> simp [h]
    · intro x y; simp [Prod.ext_iff, and_comm]
    · intro t ti ht
      refine ⟨fun p => (p.1 * ti, p.2), fun q => (q.1 * t, q.2), ?_, ?_, ?_, ?_⟩
      · rintro ⟨x, y⟩ h; simp only at h ⊢; linear_combination ti * h + ht
      · rintro ⟨x, y⟩ h; simp only at h ⊢; linear_combination t * h
      · rintro ⟨x, y⟩ h; simp only at h ⊢; ext <;> simp only; linear_combination x * ht
      · rintro ⟨x, y⟩ h; simp only at h ⊢; ext <;> simp only; linear_combination x * ht
  · intro K _
    dsimp only
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, ?_, ?_, fun _ => by simp, fun _ => by simp, fun _ => rfl, fun _ => rfl, ?_, ?_,
      fun _ h => ⟨h, h⟩, fun _ => rfl, fun _ => rfl⟩
    · intro h; simpa [Prod.ext_iff] using h
    · intro p; constructor <;> ext <;> simp
    · rintro ⟨x, y⟩; constructor
      · rintro ⟨q, hq⟩; simp [Prod.ext_iff] at hq; exact hq.1.symm
      · intro h; exact ⟨(y, 0), by simp at h; simp [h]⟩
    · rintro ⟨x, y⟩; simp
  · intro R V _ _ _ N Wm1 W0 hNN hW1 hW0 hinj hsurj
    refine ⟨fun w => ⟨hsurj w, fun ⟨v, hv⟩ => hv ▸ hW1 v⟩, fun v => ⟨hW0 v, fun h => ?_⟩⟩
    have := hinj v 0 (by rw [h, map_zero])
    simpa using this
  · intro K _ h2 h3
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v; ext <;> simp; ring
    · intro v; ext <;> simp; ring
    · intro v; simp
    · intro v; simp
    · intro E' hadd hsmul hH hF
      exact x186w2_euniq K h2 h3 E' hadd hsmul hH hF
