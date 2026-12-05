import OMAStatements.S_mo_353604
import Mathlib
open OMA.S_mo_353604

theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc h D N hD hN hpos hd hn
  have ha : a ∈ Set.Icc a b := ⟨le_rfl,hab.le⟩
  have base : Eigen p q w a b (-c) false := by
    refine ⟨fun _ => 1, fun _ => 0, ⟨a, ha, one_ne_zero⟩, ?_, by simp⟩
    intro x hx
    constructor
    · simpa using (hasDerivWithinAt_const x (Set.Icc a b) (1:ℝ))
    · simpa [(h x hx).2.2] using (hasDerivWithinAt_const x (Set.Icc a b) (0:ℝ))
  obtain ⟨j,hj⟩ := (hn _).1 base
  have incl (i : ℕ) : D i ∈ Set.range N := by
    obtain ⟨y,v,hy,der,bd⟩ := (hd _).2 ⟨i,rfl⟩
    apply (hn _).1
    have hL : 0 < c + D i := by linarith [hD.monotone (Nat.zero_le i)]
    refine ⟨v, fun x => (-(c+D i)*A)*y x, ?_, ?_, ?_⟩
    · by_contra! hz
      obtain ⟨x,hx,hyx⟩ := hy
      have hv := (der x hx).2.congr_of_mem (f₁ := fun _ => (0:ℝ)) (fun t ht => (hz t ht).symm) hx
      have he := (uniqueDiffOn_Icc hab x hx).eq_deriv _ hv (hasDerivWithinAt_const x _ 0)
      rw [(h x hx).2.2] at he
      have hnz : -(c * w x + D i * w x) ≠ 0 := by
        have := mul_pos hL (h x hx).1
        intro hh
        nlinarith
      exact hyx ((mul_eq_zero.mp he).resolve_left hnz)
    · intro x hx
      obtain ⟨hw,hpw,hq⟩ := h x hx
      have hp : p x ≠ 0 := by intro he; rw [he,zero_mul] at hpw; linarith
      constructor
      · apply (der x hx).2.congr_deriv
        rw [hq, ← hpw]
        field_simp
        <;> ring
      · apply (HasDerivWithinAt.const_mul (-(c+D i)*A) (der x hx).1).congr_deriv
        rw [hq, ← hpw]
        field_simp
        <;> ring
    · change y a = 0 ∧ y b = 0 at bd
      simp [bd.1,bd.2]
  choose k hk using incl
  have hmono : StrictMono k := by intro i t hit; exact hN.lt_iff_lt.mp (by simpa only [hk] using hD hit)
  have lower : ∀ i, i+1 ≤ k i := by
    intro i
    induction i with
    | zero => have : j < k 0 := hN.lt_iff_lt.mp (by rw [hj,hk]; linarith); omega
    | succ i ih =>
      have hh : k i < k (i+1) := hmono (Nat.lt_succ_self i)
      change i+1+1 ≤ k (i+1)
      omega
  intro i
  exact (hN.monotone (lower i)).trans_eq (hk i)
