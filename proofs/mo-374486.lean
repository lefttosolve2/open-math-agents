import OMAStatements.S_mo_374486
import Mathlib

namespace OMA.Aux374486

open OMA.S_mo_374486

theorem pw_gauge {K V E : Type} [Field K] {s t : E → V} (w z : E → K) (g : V → K)
    (hg : ∀ v, g v ≠ 0) (hz : ∀ e, z e = g (t e) * w e / g (s e)) {u v : V}
    (p : Path s t u v) : pathWeight z p * g u = g v * pathWeight w p := by
  induction p with
  | nil => simp [pathWeight, mul_comm]
  | snoc e p ih =>
    have h1 := hg (s e)
    have e1 : pathWeight z (Path.snoc e p) = pathWeight z p * z e := rfl
    have e2 : pathWeight w (Path.snoc e p) = pathWeight w p * w e := rfl
    rw [e1, e2, mul_right_comm, ih, hz e]
    field_simp

theorem tr_gauge {K V E : Type} [Field K] {s t : E → V} {B : Set E} (w z : E → K) (g : V → K)
    (hg : ∀ v, g v ≠ 0) (hz : ∀ e, z e = g (t e) * w e / g (s e)) (hw : ∀ e ∈ B, w e ≠ 0)
    {u v : V} (p : Walk s t B u v) : transport z p * g u = g v * transport w p := by
  induction p with
  | nil => simp [transport, mul_comm]
  | fwd e he p ih =>
    have h1 := hg (s e)
    have e1 : transport z (Walk.fwd e he p) = transport z p * z e := rfl
    have e2 : transport w (Walk.fwd e he p) = transport w p * w e := rfl
    rw [e1, e2, mul_right_comm, ih, hz e]
    field_simp
  | rev e he p ih =>
    have h1 := hg (s e)
    have h2 := hg (t e)
    have h3 := hw e he
    have e1 : transport z (Walk.rev e he p) = transport z p * (z e)⁻¹ := rfl
    have e2 : transport w (Walk.rev e he p) = transport w p * (w e)⁻¹ := rfl
    rw [e1, e2, mul_right_comm, ih, hz e]
    field_simp

theorem tr_ne {K V E : Type} [Field K] {s t : E → V} {B : Set E} (w : E → K)
    (hw : ∀ e ∈ B, w e ≠ 0) {u v : V} (p : Walk s t B u v) : transport w p ≠ 0 := by
  induction p with
  | nil => simp [transport]
  | fwd e he p ih => simp [transport, ih, hw e he]
  | rev e he p ih => simp [transport, ih, hw e he]

theorem walk_const {V E : Type} {s t : E → V} {B : Set E} (f : V → Bool)
    (hf : ∀ e ∈ B, f (s e) = f (t e)) {u v : V} (p : Walk s t B u v) : f u = f v := by
  induction p with
  | nil => rfl
  | fwd e he p ih => rw [ih]; exact hf e he
  | rev e he p ih => rw [ih]; exact (hf e he).symm

end OMA.Aux374486

open OMA.S_mo_374486 OMA.Aux374486

theorem OMA.solution : type_of% @OMA.S_mo_374486.main := by
  intro K V E _ s t A B R w hv
  obtain ⟨hB, hA, hR⟩ := hv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    classical
    refine ⟨⟨a, ha⟩, fun v => ?_⟩
    have hf : ∀ e ∈ B, decide (Nonempty (Walk s t B a (s e))) =
        decide (Nonempty (Walk s t B a (t e))) := by
      intro e he
      rw [decide_eq_decide]
      exact ⟨fun ⟨q⟩ => ⟨Walk.fwd e he q⟩, fun ⟨q⟩ => ⟨Walk.rev e he q⟩⟩
    have h1 := h (fun x => decide (Nonempty (Walk s t B a x))) hf a ha v v.2
    have h2 : decide (Nonempty (Walk s t B a a)) = true := decide_eq_true ⟨Walk.nil a⟩
    exact of_decide_eq_true (h1 ▸ h2)
  · rintro ⟨r, hr⟩
    refine ⟨⟨r.1, r.2⟩, fun f hf u hu v hv => ?_⟩
    obtain ⟨p1⟩ := hr ⟨u, hu⟩
    obtain ⟨p2⟩ := hr ⟨v, hv⟩
    exact (walk_const f hf p1).symm.trans (walk_const f hf p2)
  · intro r p hp
    classical
    have hw : ∀ e ∈ B, w e ≠ 0 := fun e he => (hB e).mpr he
    have htr : ∀ v : A, transport w (p v) ≠ 0 := fun v => tr_ne w hw (p v)
    let α : V → K := fun v => if h : v ∈ A then (transport w (p ⟨v, h⟩))⁻¹ else 1
    have hα : ∀ v, α v ≠ 0 := by
      intro v
      by_cases h : v ∈ A
      · simp only [α, dif_pos h]; exact inv_ne_zero (htr ⟨v, h⟩)
      · simp only [α, dif_neg h]; exact one_ne_zero
    have hαA : ∀ v : A, α v = (transport w (p v))⁻¹ := fun v => dif_pos v.2
    have hαr : α r = 1 := by
      rw [hαA r, hp]; simp [transport]
    have hz0 : ∀ e, (fun e => α (t e) * w e / α (s e)) e = α (t e) * w e / α (s e) :=
      fun e => rfl
    refine ⟨fun e => α (t e) * w e / α (s e), ⟨⟨?_, hA, ?_⟩, ⟨α, hα, fun e => rfl⟩, ?_⟩, ?_⟩
    · intro e
      rw [← hB e]
      have h1 := hα (t e)
      have h2 := hα (s e)
      simp [h1, h2]
    · intro u hu v r' hr'
      have h0 := hR u hu v r' hr'
      have key : r'.sum (fun q c => c * pathWeight (fun e => α (t e) * w e / α (s e)) q) * α u
          = α v * r'.sum (fun q c => c * pathWeight w q) := by
        rw [Finsupp.mul_sum, Finsupp.sum_mul]
        apply Finsupp.sum_congr
        intro q _
        rw [mul_assoc, pw_gauge w _ α hα hz0 q]; ring
      rw [h0, mul_zero] at key
      exact (mul_eq_zero.mp key).resolve_right (hα u)
    · intro v
      have h1 := tr_gauge w _ α hα hz0 hw (p v)
      rw [hαr, hαA v, mul_one, inv_mul_cancel₀ (htr v)] at h1
      exact h1
    · rintro z' ⟨hV', ⟨g', hg', hz'⟩, htr'⟩
      funext e
      have hg'A : ∀ v : A, g' v = g' r * α v := by
        intro v
        have h1 := tr_gauge w z' g' hg' hz' hw (p v)
        rw [htr' v, one_mul] at h1
        rw [hαA v, h1, mul_assoc, mul_inv_cancel₀ (htr v), mul_one]
      by_cases he : e ∈ B
      · obtain ⟨hs, ht⟩ := hA e he
        have e1 := hg'A ⟨_, hs⟩
        have e2 := hg'A ⟨_, ht⟩
        simp only at e1 e2
        rw [hz' e, e1, e2]
        have h1 := hg' r
        have h2 := hα (s e)
        field_simp
      · have h0 : w e = 0 := by
          by_contra h; exact he ((hB e).mp h)
        simp [hz' e, h0]
