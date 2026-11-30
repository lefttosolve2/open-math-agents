import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R4.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R4.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Double count. Let deg x be the number of triples of W with first coordinate x, and U_z the triples e of W
whose first coordinate occurs with third coordinate z. By injectivity of e -> (e.1, e.3), the number of z with
e in U_z is deg e.1, so the sizes of the U_z sum to the sum of deg^2, which is at least |W|^2 / n by
Cauchy-Schwarz. The largest U_z has n |U_z| at least that sum. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1.H2 := by
  intro X _ _ W hinj
  classical
  have hfib : ∀ x : X, ((Finset.univ : Finset X).filter (fun z => ∃ p ∈ W, p.1 = x ∧ p.2.2 = z)).card
      = (W.filter (fun e => e.1 = x)).card := by
    intro x
    have himg : (Finset.univ : Finset X).filter (fun z => ∃ p ∈ W, p.1 = x ∧ p.2.2 = z)
        = (W.filter (fun e => e.1 = x)).image (fun e => e.2.2) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, h1, h2⟩; exact ⟨p, ⟨hp, h1⟩, h2⟩
      · rintro ⟨p, ⟨hp, h1⟩, h2⟩; exact ⟨p, hp, h1, h2⟩
    rw [himg]
    apply Finset.card_image_of_injOn
    intro e1 h1 e2 h2 h
    have m1 := Finset.mem_filter.1 (Finset.mem_coe.1 h1)
    have m2 := Finset.mem_filter.1 (Finset.mem_coe.1 h2)
    have h' : e1.2.2 = e2.2.2 := h
    exact hinj (Finset.mem_coe.2 m1.1) (Finset.mem_coe.2 m2.1) (Prod.ext (m1.2.trans m2.2.symm) h')
  have hswap : ∑ z : X, (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card
      = ∑ e ∈ W, (W.filter (fun e' => e'.1 = e.1)).card := by
    calc ∑ z : X, (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card
        = ∑ z : X, ∑ e ∈ W, if (∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z) then 1 else 0 :=
          Finset.sum_congr rfl (fun z _ => Finset.card_filter _ _)
      _ = ∑ e ∈ W, ∑ z : X, if (∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z) then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ W, (W.filter (fun e' => e'.1 = e.1)).card := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [← Finset.card_filter, hfib]
  have hdeg : ∑ e ∈ W, (W.filter (fun e' => e'.1 = e.1)).card
      = ∑ x : X, (W.filter (fun e => e.1 = x)).card ^ 2 := by
    rw [← Finset.sum_fiberwise W (fun e => e.1) (fun e => (W.filter (fun e' => e'.1 = e.1)).card)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : ∀ e ∈ W.filter (fun e => e.1 = x),
        (W.filter (fun e' => e'.1 = e.1)).card = (W.filter (fun e' => e'.1 = x)).card := by
      intro e he
      rw [(Finset.mem_filter.1 he).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, sq]
  have hW : W.card = ∑ x : X, (W.filter (fun e => e.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ e.1)
  have hcs : W.card ^ 2 ≤ Fintype.card X * ∑ x : X, (W.filter (fun e => e.1 = x)).card ^ 2 := by
    rw [hW]
    exact sq_sum_le_card_mul_sum_sq
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image (Finset.univ : Finset X)
    (fun z => (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card) Finset.univ_nonempty
  have hmax : ∑ z' : X, (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z')).card
      ≤ Fintype.card X * (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card := by
    calc ∑ z' : X, (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z')).card
        ≤ ∑ _z' : X, (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card :=
          Finset.sum_le_sum (fun z' hz' => hz z' hz')
      _ = Fintype.card X * (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card := by
          simp [Finset.card_univ]
  refine ⟨z, W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z), Finset.filter_subset _ _, ?_,
    fun e he => (Finset.mem_filter.1 he).2⟩
  rw [← hdeg, ← hswap] at hcs
  calc W.card ^ 2 ≤ Fintype.card X * ∑ z' : X, (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z')).card := hcs
    _ ≤ Fintype.card X * (Fintype.card X * (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card) :=
        Nat.mul_le_mul_left _ hmax
    _ = (W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card * Fintype.card X ^ 2 := by ring
