import OMAStatements.S_mo_477465
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MO477465Proof

open OMA.S_mo_477465
open scoped BigOperators

/-! ### Part 1: Peak statistics on Dyck words -/

private def ValidFrom : ℕ → List DyckStep → Prop
  | _, [] => True
  | h, DyckStep.U :: rest => ValidFrom (h + 1) rest
  | h, DyckStep.D :: rest => 1 ≤ h ∧ ValidFrom (h - 1) rest

private def endHeight : ℕ → List DyckStep → ℕ
  | h, [] => h
  | h, DyckStep.U :: rest => endHeight (h + 1) rest
  | h, DyckStep.D :: rest => endHeight (h - 1) rest

private lemma validFrom_of_count_le :
    ∀ (l : List DyckStep) (h : ℕ),
      (∀ i, (l.take i).count DyckStep.D ≤ h + (l.take i).count DyckStep.U) → ValidFrom h l
  | [], _, _ => trivial
  | DyckStep.U :: rest, h, hle => by
      apply validFrom_of_count_le rest (h + 1)
      intro i
      have hi := hle (i + 1)
      simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, beq_iff_eq,
        reduceCtorEq, ite_true, ite_false] at hi
      omega
  | DyckStep.D :: rest, h, hle => by
      have h1 := hle 1
      simp only [List.take_succ_cons, List.take_zero, List.count_cons, List.count_nil,
        beq_self_eq_true, beq_iff_eq, reduceCtorEq, ite_true, ite_false] at h1
      refine ⟨by omega, validFrom_of_count_le rest (h - 1) ?_⟩
      intro i
      have hi := hle (i + 1)
      simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, beq_iff_eq,
        reduceCtorEq, ite_true, ite_false] at hi
      omega

private lemma endHeight_eq :
    ∀ (l : List DyckStep) (h : ℕ),
      ValidFrom h l → endHeight h l + l.count DyckStep.D = h + l.count DyckStep.U
  | [], h, _ => by simp [endHeight]
  | DyckStep.U :: rest, h, hv => by
      have ih := endHeight_eq rest (h + 1) hv
      simp only [endHeight, List.count_cons, beq_self_eq_true, beq_iff_eq, reduceCtorEq,
        ite_true, ite_false]
      omega
  | DyckStep.D :: rest, h, hv => by
      have ih := endHeight_eq rest (h - 1) hv.2
      have hh : 1 ≤ h := hv.1
      simp only [endHeight, List.count_cons, beq_self_eq_true, beq_iff_eq, reduceCtorEq,
        ite_true, ite_false]
      omega

private lemma validFrom_dyck (d : DyckWord) : ValidFrom 0 d.toList :=
  validFrom_of_count_le d.toList 0 (fun i => by simpa using d.count_D_le_count_U i)

private lemma endHeight_dyck (d : DyckWord) : endHeight 0 d.toList = 0 := by
  have h1 := endHeight_eq d.toList 0 (validFrom_dyck d)
  have h2 := d.count_U_eq_count_D
  omega

private lemma peakStatsAux_ge :
    ∀ (h : ℕ) (l : List DyckStep), (peakStatsAux h l).2 ≤ (peakStatsAux h l).1
  | _, [] => le_rfl
  | _, [DyckStep.U] => le_rfl
  | h, DyckStep.U :: DyckStep.U :: rest => by
      simpa [peakStatsAux] using peakStatsAux_ge (h + 1) (DyckStep.U :: rest)
  | h, DyckStep.U :: DyckStep.D :: rest => by
      have ih := peakStatsAux_ge h rest
      simp only [peakStatsAux]
      omega
  | h, DyckStep.D :: rest => by
      simpa [peakStatsAux] using peakStatsAux_ge (h - 1) rest
termination_by _ l => l.length

private lemma peakStatsAux_shift :
    ∀ (h k : ℕ) (l : List DyckStep), ValidFrom h l →
      (peakStatsAux (h + k) l).1 = (peakStatsAux h l).1 + k * (peakStatsAux h l).2 ∧
      (peakStatsAux (h + k) l).2 = (peakStatsAux h l).2
  | _, _, [], _ => ⟨by simp [peakStatsAux], rfl⟩
  | _, _, [DyckStep.U], _ => ⟨by simp [peakStatsAux], rfl⟩
  | h, k, DyckStep.U :: DyckStep.U :: rest, hv => by
      have ih := peakStatsAux_shift (h + 1) k (DyckStep.U :: rest) hv
      have hadd : h + k + 1 = h + 1 + k := by omega
      simpa [peakStatsAux, hadd] using ih
  | h, k, DyckStep.U :: DyckStep.D :: rest, hv => by
      have hv' : ValidFrom h rest := by
        simpa [ValidFrom] using hv.2
      have ih := peakStatsAux_shift h k rest hv'
      refine ⟨?_, ?_⟩
      · simp only [peakStatsAux, ih.1, ih.2]; ring
      · simp only [peakStatsAux, ih.2]
  | h, k, DyckStep.D :: rest, hv => by
      have hh : 1 ≤ h := hv.1
      have ih := peakStatsAux_shift (h - 1) k rest hv.2
      have hsub : h + k - 1 = h - 1 + k := by omega
      simpa [peakStatsAux, hsub] using ih
termination_by _ _ l => l.length

private lemma endsWithD_tail {s : DyckStep} {r : List DyckStep}
    (h : ∃ u, s :: r = u ++ [DyckStep.D]) :
    r = [] ∨ ∃ u, r = u ++ [DyckStep.D] := by
  rcases h with ⟨u, hu⟩
  cases u with
  | nil =>
      simp only [List.nil_append, List.cons.injEq] at hu
      exact Or.inl hu.2
  | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hu
      exact Or.inr ⟨t, hu.2⟩

private lemma peakStatsAux_append :
    ∀ (h : ℕ) (l₁ l₂ : List DyckStep),
      ValidFrom h l₁ →
      (l₁ = [] ∨ ∃ u, l₁ = u ++ [DyckStep.D]) →
      peakStatsAux h (l₁ ++ l₂) =
        ((peakStatsAux h l₁).1 + (peakStatsAux (endHeight h l₁) l₂).1,
         (peakStatsAux h l₁).2 + (peakStatsAux (endHeight h l₁) l₂).2)
  | h, [], l₂, _, _ => by
      simp [peakStatsAux, endHeight]
  | _, [DyckStep.U], _, _, hlast => by
      rcases hlast with h0 | ⟨u, hu⟩
      · cases h0
      · cases u with
        | nil => simp at hu
        | cons a t =>
            simp only [List.cons_append, List.cons.injEq] at hu
            exact absurd hu.2.symm (List.append_ne_nil_of_right_ne_nil t (by simp))
  | h, DyckStep.U :: DyckStep.U :: rest, l₂, hv, hlast => by
      have hlast' : DyckStep.U :: rest = [] ∨ ∃ u, DyckStep.U :: rest = u ++ [DyckStep.D] := by
        rcases hlast with h0 | h1
        · cases h0
        · exact endsWithD_tail h1
      have ih := peakStatsAux_append (h + 1) (DyckStep.U :: rest) l₂ hv hlast'
      simpa [peakStatsAux, endHeight] using ih
  | h, DyckStep.U :: DyckStep.D :: rest, l₂, hv, hlast => by
      have hv' : ValidFrom h rest := by simpa [ValidFrom] using hv.2
      have hlast' : rest = [] ∨ ∃ u, rest = u ++ [DyckStep.D] := by
        rcases hlast with h0 | h1
        · cases h0
        · rcases endsWithD_tail h1 with h2 | h2
          · cases h2
          · exact endsWithD_tail h2
      have ih := peakStatsAux_append h rest l₂ hv' hlast'
      have heh : endHeight h (DyckStep.U :: DyckStep.D :: rest) = endHeight h rest := by
        simp [endHeight]
      simp only [List.cons_append, peakStatsAux, heh, ih]
      ext <;> simp <;> omega
  | h, DyckStep.D :: rest, l₂, hv, hlast => by
      have hlast' : rest = [] ∨ ∃ u, rest = u ++ [DyckStep.D] := by
        rcases hlast with h0 | h1
        · cases h0
        · exact endsWithD_tail h1
      have ih := peakStatsAux_append (h - 1) rest l₂ hv.2 hlast'
      simpa [peakStatsAux, endHeight] using ih
termination_by _ l₁ _ => l₁.length

private lemma dyck_endsWithD (d : DyckWord) :
    d.toList = [] ∨ ∃ u, d.toList = u ++ [DyckStep.D] := by
  by_cases h : d.toList = []
  · exact Or.inl h
  · refine Or.inr ⟨d.toList.dropLast, ?_⟩
    have hlast : d.toList.getLast h = DyckStep.D := d.getLast_eq_D h
    rw [← hlast]
    exact (List.dropLast_append_getLast h).symm

private lemma numPeaks_le_sumPeakHeights (d : DyckWord) :
    numPeaks d ≤ sumPeakHeights d :=
  peakStatsAux_ge 0 d.toList

private lemma sumPeakHeights_zero : sumPeakHeights 0 = 0 := rfl
private lemma numPeaks_zero : numPeaks 0 = 0 := rfl

private lemma sumPeakHeights_add (p q : DyckWord) :
    sumPeakHeights (p + q) = sumPeakHeights p + sumPeakHeights q := by
  have happ := peakStatsAux_append 0 p.toList q.toList (validFrom_dyck p) (dyck_endsWithD p)
  rw [endHeight_dyck] at happ
  exact congrArg Prod.fst happ

private lemma numPeaks_add (p q : DyckWord) :
    numPeaks (p + q) = numPeaks p + numPeaks q := by
  have happ := peakStatsAux_append 0 p.toList q.toList (validFrom_dyck p) (dyck_endsWithD p)
  rw [endHeight_dyck] at happ
  exact congrArg Prod.snd happ

private lemma sumPeakHeights_nest_zero : sumPeakHeights (0 : DyckWord).nest = 1 := rfl
private lemma numPeaks_nest_zero : numPeaks (0 : DyckWord).nest = 1 := rfl

private lemma peakStats_nest_of_ne_zero (p : DyckWord) (hp : p ≠ 0) :
    peakStatsAux 0 p.nest.toList = (sumPeakHeights p + numPeaks p, numPeaks p) := by
  have hne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr hp
  have hhead : p.toList.head hne = DyckStep.U := p.head_eq_U hne
  obtain ⟨s, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hs : s = DyckStep.U := by simpa [hcons] using hhead
  subst hs
  have hnest : p.nest.toList = DyckStep.U :: DyckStep.U :: (rest ++ [DyckStep.D]) := by
    change [DyckStep.U] ++ p.toList ++ [DyckStep.D] = _
    simp [hcons]
  have hstep : peakStatsAux 0 p.nest.toList = peakStatsAux 1 (p.toList ++ [DyckStep.D]) := by
    rw [hnest]
    simp only [peakStatsAux, hcons, List.cons_append]
  rw [hstep]
  have hv1 : ValidFrom 1 p.toList := by
    apply validFrom_of_count_le p.toList 1
    intro i
    have := p.count_D_le_count_U i
    omega
  have heh1 : endHeight 1 p.toList = 1 := by
    have h1 := endHeight_eq p.toList 1 hv1
    have h2 := p.count_U_eq_count_D
    omega
  have happ := peakStatsAux_append 1 p.toList [DyckStep.D] hv1 (dyck_endsWithD p)
  rw [heh1] at happ
  have hD : peakStatsAux 1 [DyckStep.D] = (0, 0) := rfl
  rw [hD] at happ
  have hsh := peakStatsAux_shift 0 1 p.toList (validFrom_dyck p)
  rw [happ]
  ext
  · simp [sumPeakHeights, numPeaks, hsh.1]
  · simp [numPeaks, hsh.2]

private lemma sumPeakHeights_nest_of_ne_zero (p : DyckWord) (hp : p ≠ 0) :
    sumPeakHeights p.nest = sumPeakHeights p + numPeaks p := by
  simpa [sumPeakHeights] using congrArg Prod.fst (peakStats_nest_of_ne_zero p hp)

private lemma numPeaks_nest_of_ne_zero (p : DyckWord) (hp : p ≠ 0) :
    numPeaks p.nest = numPeaks p := by
  simpa [numPeaks] using congrArg Prod.snd (peakStats_nest_of_ne_zero p hp)

private def w (d : DyckWord) : ℕ :=
  sumPeakHeights d - numPeaks d

private lemma w_zero : w 0 = 0 := rfl

private lemma w_add (p q : DyckWord) : w (p + q) = w p + w q := by
  have hp := numPeaks_le_sumPeakHeights p
  have hq := numPeaks_le_sumPeakHeights q
  simp only [w, sumPeakHeights_add, numPeaks_add]
  omega

private lemma w_nest_zero : w (0 : DyckWord).nest = 0 := rfl

private lemma w_nest_of_ne_zero (p : DyckWord) (hp : p ≠ 0) :
    w p.nest = w p + numPeaks p := by
  have hle := numPeaks_le_sumPeakHeights p
  simp only [w, sumPeakHeights_nest_of_ne_zero p hp, numPeaks_nest_of_ne_zero p hp]
  omega

/-! ### Part 2: Bound `w d ≤ d.semilength ^ 2 / 4` and row polynomial `R n = K 0 n` -/

private lemma numPeaks_and_w_bound (d : DyckWord) :
    numPeaks d ≤ d.semilength ∧ w d ≤ numPeaks d * (d.semilength - numPeaks d) := by
  by_cases hd : d = 0
  · subst hd
    simp [numPeaks_zero, w_zero]
  · have hlt1 : d.insidePart.semilength < d.semilength := DyckWord.semilength_insidePart_lt hd
    have hlt2 : d.outsidePart.semilength < d.semilength := DyckWord.semilength_outsidePart_lt hd
    have ih1 := numPeaks_and_w_bound d.insidePart
    have ih2 := numPeaks_and_w_bound d.outsidePart
    have hdecomp : d.insidePart.nest + d.outsidePart = d :=
      DyckWord.nest_insidePart_add_outsidePart hd
    have hnest_bound :
        numPeaks d.insidePart.nest ≤ d.insidePart.nest.semilength ∧
        w d.insidePart.nest ≤
          numPeaks d.insidePart.nest * (d.insidePart.nest.semilength - numPeaks d.insidePart.nest) := by
      by_cases hp : d.insidePart = 0
      · rw [hp, numPeaks_nest_zero, w_nest_zero]
        simp
      · rw [numPeaks_nest_of_ne_zero _ hp, w_nest_of_ne_zero _ hp, DyckWord.semilength_nest]
        refine ⟨by omega, ?_⟩
        have hsub : d.insidePart.semilength + 1 - numPeaks d.insidePart =
            (d.insidePart.semilength - numPeaks d.insidePart) + 1 := by omega
        rw [hsub, mul_add, mul_one]
        exact Nat.add_le_add_right ih1.2 _
    rw [← hdecomp, numPeaks_add, w_add, DyckWord.semilength_add]
    refine ⟨by omega, ?_⟩
    set a₁ := numPeaks d.insidePart.nest
    set b₁ := d.insidePart.nest.semilength - a₁
    set a₂ := numPeaks d.outsidePart
    set b₂ := d.outsidePart.semilength - a₂
    have hsub : d.insidePart.nest.semilength + d.outsidePart.semilength - (a₁ + a₂) = b₁ + b₂ := by
      omega
    rw [hsub]
    calc
      w d.insidePart.nest + w d.outsidePart ≤ a₁ * b₁ + a₂ * b₂ :=
        Nat.add_le_add hnest_bound.2 ih2.2
      _ ≤ (a₁ + a₂) * (b₁ + b₂) := by nlinarith
termination_by d.semilength

private lemma w_le_sq_div_four (d : DyckWord) : w d ≤ d.semilength ^ 2 / 4 := by
  have hb := numPeaks_and_w_bound d
  have h4 : 4 * (numPeaks d * (d.semilength - numPeaks d)) ≤ d.semilength ^ 2 := by
    have hle : numPeaks d ≤ d.semilength := hb.1
    zify [hle]
    nlinarith [sq_nonneg ((numPeaks d : ℤ) - ((d.semilength : ℤ) - (numPeaks d : ℤ)))]
  exact hb.2.trans ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith))

private noncomputable def K (m n : ℕ) : Polynomial ℤ :=
  ∑ d : { d : DyckWord // d.semilength = n },
    Polynomial.X ^ (w d.1 + m * numPeaks d.1)

private lemma R_eq_K_zero (n : ℕ) : R n = K 0 n := by
  unfold R K
  have hmaps : ∀ d ∈ (Finset.univ : Finset { d : DyckWord // d.semilength = n }),
      w d.1 ∈ Finset.range (n ^ 2 / 4 + 1) := by
    intro d _
    rw [Finset.mem_range]
    have hle := w_le_sq_div_four d.1
    rw [d.2] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcongr :
      ∑ d ∈ Finset.univ.filter (fun d : { d : DyckWord // d.semilength = n } => w d.1 = k),
        Polynomial.X ^ (w d.1 + 0 * numPeaks d.1) =
      ∑ _d ∈ Finset.univ.filter (fun d : { d : DyckWord // d.semilength = n } => w d.1 = k),
        (Polynomial.X ^ k : Polynomial ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hwk : w d.1 = k := (Finset.mem_filter.mp hd).2
    simp [hwk]
  rw [hcongr, Finset.sum_const, natCast_zsmul]
  rfl

/-! ### Part 3: First-return decomposition and the `K` recurrence -/

private lemma semilength_eq_zero_iff (d : DyckWord) : d.semilength = 0 ↔ d = 0 := by
  constructor
  · intro h
    have hlen : d.toList.length = 0 := by
      have := d.two_mul_semilength_eq_length
      omega
    exact DyckWord.toList_eq_nil.mp (List.eq_nil_of_length_eq_zero hlen)
  · rintro rfl
    rfl

private lemma K_zero (m : ℕ) : K m 0 = 1 := by
  unfold K
  have huniq : (Finset.univ : Finset { d : DyckWord // d.semilength = 0 }) = {⟨0, rfl⟩} := by
    ext ⟨d, hd⟩
    simp [semilength_eq_zero_iff d |>.mp hd]
  rw [huniq, Finset.sum_singleton]
  simp [w_zero, numPeaks_zero]

private noncomputable def conv (f g : ℕ → Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1), f j * g (n - j)

private lemma conv_zero (f g : ℕ → Polynomial ℤ) : conv f g 0 = f 0 * g 0 := by
  simp [conv]

private lemma conv_comm (f g : ℕ → Polynomial ℤ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [show n - (n - j) = j by omega, mul_comm]

private lemma conv_assoc (f g h : ℕ → Polynomial ℤ) (n : ℕ) :
    conv (conv f g) h n = conv f (conv g h) n := by
  have hlhs : conv (conv f g) h n =
      ∑ x ∈ (Finset.range (n + 1)).sigma (fun k => Finset.range (k + 1)),
        f x.2 * g (x.1 - x.2) * h (n - x.1) := by
    unfold conv
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  have hrhs : conv f (conv g h) n =
      ∑ y ∈ (Finset.range (n + 1)).sigma (fun i => Finset.range (n - i + 1)),
        f y.1 * g y.2 * h (n - y.1 - y.2) := by
    unfold conv
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 - x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · intro ⟨k₁, i₁⟩ hx₁ ⟨k₂, i₂⟩ hx₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
    rcases hEq with ⟨hi, hsub⟩
    exact Sigma.ext (by dsimp; omega) (heq_of_eq hi)
  · intro ⟨i, j⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨i + j, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · intro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    have hsub : n - i - (k - i) = n - k := by omega
    simp only [hsub]

private def dyckSuccEquiv (n : ℕ) :
    { d : DyckWord // d.semilength = n + 1 } ≃
    Σ a : Fin (n + 1),
      { p : DyckWord // p.semilength = a.1 } × { q : DyckWord // q.semilength = n - a.1 } where
  toFun d :=
    have hd0 : d.1 ≠ 0 := by
      intro h
      have h0 := d.2
      rw [h] at h0
      simp at h0
    have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hd0
    ⟨⟨d.1.insidePart.semilength, by omega⟩,
     ⟨⟨d.1.insidePart, rfl⟩, ⟨d.1.outsidePart, by dsimp; omega⟩⟩⟩
  invFun x := ⟨x.2.1.1.nest + x.2.2.1, by
    have ha := x.1.2
    simp [x.2.1.2, x.2.2.2]
    omega⟩
  left_inv d := by
    have hd0 : d.1 ≠ 0 := by
      intro h
      have h0 := d.2
      rw [h] at h0
      simp at h0
    exact Subtype.ext (DyckWord.nest_insidePart_add_outsidePart hd0)
  right_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨⟨p, hp⟩, ⟨q, hq⟩⟩⟩
    have hne : p.nest ≠ 0 := DyckWord.nest_ne_zero
    have hin : (p.nest + q).insidePart = p := by
      rw [DyckWord.insidePart_add hne, DyckWord.insidePart_nest]
    have hout : (p.nest + q).outsidePart = q := by
      rw [DyckWord.outsidePart_add hne, DyckWord.outsidePart_nest, zero_add]
    have ha' : (p.nest + q).insidePart.semilength = a := by rw [hin, hp]
    refine Sigma.ext (Fin.ext ha') ?_
    cases ha'
    simp only [heq_eq_eq, Prod.mk.injEq]
    exact ⟨Subtype.ext hin, Subtype.ext hout⟩

private lemma K_succ (m n : ℕ) :
    K m (n + 1) = conv (K m) (K (m + 1)) n - (1 - Polynomial.X ^ m) * K m n := by
  have hsplit :
      K m (n + 1) =
        ∑ a : Fin (n + 1),
          ∑ p : { p : DyckWord // p.semilength = a.1 },
            ∑ q : { q : DyckWord // q.semilength = n - a.1 },
              Polynomial.X ^ (w (p.1.nest + q.1) + m * numPeaks (p.1.nest + q.1)) := by
    unfold K
    rw [Fintype.sum_equiv (dyckSuccEquiv n) _ (fun x =>
      Polynomial.X ^ (w (x.2.1.1.nest + x.2.2.1) + m * numPeaks (x.2.1.1.nest + x.2.2.1)))]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    · intro d
      have hd0 : d.1 ≠ 0 := by
        intro h
        have h0 := d.2
        rw [h] at h0
        simp at h0
      simp only [dyckSuccEquiv, Equiv.coe_fn_mk, DyckWord.nest_insidePart_add_outsidePart hd0]
  have hterm0 :
      ∑ p : { p : DyckWord // p.semilength = 0 },
        ∑ q : { q : DyckWord // q.semilength = n - 0 },
          Polynomial.X ^ (w (p.1.nest + q.1) + m * numPeaks (p.1.nest + q.1)) =
      Polynomial.X ^ m * K m n := by
    have huniq : (Finset.univ : Finset { p : DyckWord // p.semilength = 0 }) = {⟨0, rfl⟩} := by
      ext ⟨p, hp⟩
      simp [(semilength_eq_zero_iff p).mp hp]
    rw [huniq, Finset.sum_singleton]
    simp only [Nat.sub_zero, K, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [w_add, numPeaks_add, w_nest_zero, numPeaks_nest_zero, zero_add, ← pow_add]
    congr 1
    ring
  have hterm_pos : ∀ a : ℕ, 0 < a →
      ∑ p : { p : DyckWord // p.semilength = a },
        ∑ q : { q : DyckWord // q.semilength = n - a },
          Polynomial.X ^ (w (p.1.nest + q.1) + m * numPeaks (p.1.nest + q.1)) =
      K (m + 1) a * K m (n - a) := by
    intro a ha
    unfold K
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hp0 : p.1 ≠ 0 := by
      intro h
      have hp' := p.2
      rw [h] at hp'
      simp at hp'
      omega
    rw [w_add, numPeaks_add, w_nest_of_ne_zero _ hp0, numPeaks_nest_of_ne_zero _ hp0, ← pow_add]
    congr 1
    ring
  have hconv :
      conv (K (m + 1)) (K m) n =
        K m n + ∑ a ∈ Finset.range n, K (m + 1) (a + 1) * K m (n - (a + 1)) := by
    unfold conv
    rw [Finset.sum_range_succ', Nat.sub_zero, K_zero, one_mul, add_comm]
  let term : ℕ → Polynomial ℤ := fun a =>
    ∑ p : { p : DyckWord // p.semilength = a },
      ∑ q : { q : DyckWord // q.semilength = n - a },
        Polynomial.X ^ (w (p.1.nest + q.1) + m * numPeaks (p.1.nest + q.1))
  have hsum_eq :
      K m (n + 1) =
        Polynomial.X ^ m * K m n +
          ∑ a ∈ Finset.range n, K (m + 1) (a + 1) * K m (n - (a + 1)) := by
    rw [hsplit]
    change (∑ a : Fin (n + 1), term a.1) = _
    rw [Fin.sum_univ_eq_sum_range term (n + 1), Finset.sum_range_succ', add_comm]
    exact congrArg₂ (· + ·) hterm0 (Finset.sum_congr rfl fun a _ => hterm_pos (a + 1) (Nat.succ_pos a))
  rw [conv_comm, hconv, hsum_eq]
  ring

/-! ### Part 4: Master convolution recurrence, `P`, `Q`, and `U` -/

private lemma conv_K_step (A : ℕ → Polynomial ℤ) (m i : ℕ) :
    conv A (K m) (i + 1) - A (i + 1) =
      conv (conv A (K m)) (K (m + 1)) i - conv A (K m) i +
        Polynomial.X ^ m * conv A (K m) i := by
  have h1 : conv A (K m) (i + 1) - A (i + 1) =
      ∑ j ∈ Finset.range (i + 1), A j * K m ((i - j) + 1) := by
    unfold conv
    rw [Finset.sum_range_succ, Nat.sub_self, K_zero, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < i + 1 := Finset.mem_range.mp hj
    have hsub : i + 1 - j = (i - j) + 1 := by omega
    rw [hsub]
  rw [h1]
  have h2 :
      ∑ j ∈ Finset.range (i + 1), A j * K m ((i - j) + 1) =
      ∑ j ∈ Finset.range (i + 1),
        (A j * conv (K m) (K (m + 1)) (i - j) -
          (1 - Polynomial.X ^ m) * (A j * K m (i - j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [K_succ]
    ring
  rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change conv A (conv (K m) (K (m + 1))) i - (1 - Polynomial.X ^ m) * conv A (K m) i = _
  rw [← conv_assoc]
  ring

private noncomputable def P : ℕ → ℕ → Polynomial ℤ
  | 0 => K 0
  | k + 1 => conv (P k) (K (k + 1))

private noncomputable def Q : ℕ → ℕ → Polynomial ℤ
  | 0 => S
  | k + 1 => conv (Q k) (K k)

private noncomputable def U (c : Polynomial ℤ) : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 1
  | i + 1, d => U c i (d + 1) + c * ∑ s ∈ Finset.range (d + 1), Polynomial.X ^ s * U c i s

private lemma P_zero_val : ∀ k : ℕ, P k 0 = 1
  | 0 => K_zero 0
  | k + 1 => by
      simp only [P, conv_zero, P_zero_val k, K_zero, mul_one]

private lemma P_one_eq_K0_succ (i : ℕ) : P 1 i = K 0 (i + 1) := by
  have h := K_succ 0 i
  simp only [pow_zero, sub_self, zero_mul, sub_zero] at h
  exact h.symm

private lemma P_one_eq_R_succ (i : ℕ) : P 1 i = R (i + 1) := by
  rw [P_one_eq_K0_succ, R_eq_K_zero]

private lemma P_step (i : ℕ) : ∀ d : ℕ,
    P (d + 1) (i + 1) =
      P (d + 2) i + Polynomial.X * ∑ s ∈ Finset.range (d + 1), Polynomial.X ^ s * P (s + 1) i
  | 0 => by
      have h := conv_K_step (P 0) 1 i
      change P 1 (i + 1) - P 0 (i + 1) = P 2 i - P 1 i + Polynomial.X ^ 1 * P 1 i at h
      have h0 : P 0 (i + 1) = P 1 i := (P_one_eq_K0_succ i).symm
      rw [h0] at h
      have h' := sub_eq_iff_eq_add.mp h
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one] at h' ⊢
      rw [h']
      ring
  | d + 1 => by
      have ih := P_step i d
      have h := conv_K_step (P (d + 1)) (d + 2) i
      change P (d + 2) (i + 1) - P (d + 1) (i + 1) =
        P (d + 3) i - P (d + 2) i + Polynomial.X ^ (d + 2) * P (d + 2) i at h
      have h' := sub_eq_iff_eq_add.mp h
      rw [Finset.sum_range_succ, mul_add]
      have hpow : Polynomial.X * (Polynomial.X ^ (d + 1) * P (d + 2) i) =
          Polynomial.X ^ (d + 2) * P (d + 2) i := by
        rw [← mul_assoc, ← pow_succ']
      rw [hpow, h', ih]
      ring

private lemma U_X_eq_P : ∀ (i d : ℕ), U Polynomial.X i d = P (d + 1) i
  | 0, d => (P_zero_val (d + 1)).symm
  | i + 1, d => by
      simp only [U]
      rw [U_X_eq_P i (d + 1), P_step i d]
      congr 2
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [U_X_eq_P i s]

private lemma S_zero : S 0 = 1 := by
  rw [S]

private lemma S_succ (n : ℕ) : S (n + 1) = ∑ m ∈ Finset.range (n + 1), R m * S (n - m) := by
  rw [S]

private lemma Q_zero_val : ∀ k : ℕ, Q k 0 = 1
  | 0 => S_zero
  | k + 1 => by
      simp only [Q, conv_zero, Q_zero_val k, K_zero, mul_one]

private lemma Q_one_eq_S_succ (i : ℕ) : Q 1 i = S (i + 1) := by
  change conv S (K 0) i = S (i + 1)
  rw [conv_comm, S_succ]
  unfold conv
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [R_eq_K_zero]

private lemma Q_step (i : ℕ) : ∀ d : ℕ,
    Q (d + 1) (i + 1) =
      Q (d + 2) i + 1 * ∑ s ∈ Finset.range (d + 1), Polynomial.X ^ s * Q (s + 1) i
  | 0 => by
      have h := conv_K_step (Q 0) 0 i
      change Q 1 (i + 1) - Q 0 (i + 1) = Q 2 i - Q 1 i + Polynomial.X ^ 0 * Q 1 i at h
      have h0 : Q 0 (i + 1) = Q 1 i := (Q_one_eq_S_succ i).symm
      rw [h0] at h
      have h' := sub_eq_iff_eq_add.mp h
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul] at h' ⊢
      rw [h']
      ring
  | d + 1 => by
      have ih := Q_step i d
      have h := conv_K_step (Q (d + 1)) (d + 1) i
      change Q (d + 2) (i + 1) - Q (d + 1) (i + 1) =
        Q (d + 3) i - Q (d + 2) i + Polynomial.X ^ (d + 1) * Q (d + 2) i at h
      have h' := sub_eq_iff_eq_add.mp h
      rw [one_mul] at ih ⊢
      rw [Finset.sum_range_succ, h', ih]
      ring

private lemma U_one_eq_Q : ∀ (i d : ℕ), U 1 i d = Q (d + 1) i
  | 0, d => (Q_zero_val (d + 1)).symm
  | i + 1, d => by
      simp only [U]
      rw [U_one_eq_Q i (d + 1), Q_step i d]
      congr 2
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [U_one_eq_Q i s]

/-! ### Part 5: Loop unrolling for `innerLoop` and `runAlgo` -/

private lemma getD_set_self {α : Type*} (l : List α) (k : ℕ) (x d : α) (hk : k < l.length) :
    (l.set k x).getD k d = x := by
  simp [List.getD_eq_getElem?_getD, hk]

private lemma getD_set_ne {α : Type*} (l : List α) (k q : ℕ) (x d : α) (hne : q ≠ k) :
    (l.set k x).getD q d = l.getD q d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private lemma stepPair_length (c : Polynomial ℤ) (v : List (Polynomial ℤ)) (i j : ℕ) :
    (stepPair c v i j).length = v.length := by
  simp [stepPair]

private lemma stepPair_getD_i (c : Polynomial ℤ) (v : List (Polynomial ℤ)) (i j : ℕ)
    (hi : i < v.length) (hij : i ≠ j) :
    (stepPair c v i j).getD i 0 = v.getD i 0 + Polynomial.X ^ (j - i) * v.getD j 0 := by
  unfold stepPair
  rw [getD_set_ne _ j i _ _ hij, getD_set_self _ i _ _ hi]

private lemma stepPair_getD_j (c : Polynomial ℤ) (v : List (Polynomial ℤ)) (i j : ℕ)
    (hj : j < v.length) :
    (stepPair c v i j).getD j 0 = c * v.getD i 0 + v.getD j 0 := by
  unfold stepPair
  rw [getD_set_self _ j _ _ (by simp [hj])]

private lemma stepPair_getD_other (c : Polynomial ℤ) (v : List (Polynomial ℤ)) (i j q : ℕ)
    (hqi : q ≠ i) (hqj : q ≠ j) :
    (stepPair c v i j).getD q 0 = v.getD q 0 := by
  unfold stepPair
  rw [getD_set_ne _ j q _ _ hqj, getD_set_ne _ i q _ _ hqi]

private lemma range'_succ_right : ∀ (s m : ℕ), List.range' s (m + 1) = List.range' s m ++ [s + m]
  | s, 0 => by simp
  | s, m + 1 => by
      calc
        List.range' s (m + 2) = s :: List.range' (s + 1) (m + 1) := by rw [List.range'_succ]
        _ = s :: (List.range' (s + 1) m ++ [s + 1 + m]) := by rw [range'_succ_right (s + 1) m]
        _ = (s :: List.range' (s + 1) m) ++ [s + (m + 1)] := by
              rw [List.cons_append, show s + 1 + m = s + (m + 1) by omega]
        _ = List.range' s (m + 1) ++ [s + (m + 1)] := by rw [← List.range'_succ]

private noncomputable def innerPrefix (c : Polynomial ℤ) (i m : ℕ) (v : List (Polynomial ℤ)) :
    List (Polynomial ℤ) :=
  (List.range' (i + 1) m).foldl (fun acc j => stepPair c acc i j) v

private lemma innerPrefix_spec (c : Polynomial ℤ) (n i : ℕ) (v : List (Polynomial ℤ))
    (hlen : v.length = n) :
    ∀ m : ℕ, i + 1 + m ≤ n →
      (innerPrefix c i m v).length = n ∧
      (innerPrefix c i m v).getD i 0 =
        ∑ r ∈ Finset.range (m + 1), Polynomial.X ^ r * v.getD (i + r) 0 ∧
      (∀ r, 1 ≤ r → r ≤ m →
        (innerPrefix c i m v).getD (i + r) 0 =
          v.getD (i + r) 0 + c * ∑ s ∈ Finset.range r, Polynomial.X ^ s * v.getD (i + s) 0) ∧
      (∀ r, m < r → i + r < n →
        (innerPrefix c i m v).getD (i + r) 0 = v.getD (i + r) 0)
  | 0, _ => by
      refine ⟨hlen, ?_, fun r h1 h2 => by omega, fun _ _ _ => rfl⟩
      simp [innerPrefix]
  | m + 1, hm => by
      have ih := innerPrefix_spec c n i v hlen m (by omega)
      set wv := innerPrefix c i m v
      have hstep : innerPrefix c i (m + 1) v = stepPair c wv i (i + 1 + m) := by
        simp only [innerPrefix, range'_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil,
          wv]
      have hwj : wv.getD (i + 1 + m) 0 = v.getD (i + (m + 1)) 0 := by
        have h := ih.2.2.2 (m + 1) (by omega) (by omega)
        simpa [add_assoc, add_comm, add_left_comm] using h
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [stepPair_length, ih.1]
      · rw [stepPair_getD_i _ _ _ _ (by omega) (by omega), ih.2.1, hwj]
        have hsub : i + 1 + m - i = m + 1 := by omega
        rw [hsub, ← Finset.sum_range_succ]
      · intro r hr1 hrm
        by_cases hreq : r = m + 1
        · subst hreq
          have heq : i + (m + 1) = i + 1 + m := by omega
          rw [heq, stepPair_getD_j _ _ _ _ (by omega), ih.2.1, hwj, add_comm, ← heq]
        · rw [stepPair_getD_other _ _ _ _ _ (by omega) (by omega)]
          exact ih.2.2.1 r hr1 (by omega)
      · intro r hr hlt
        rw [stepPair_getD_other _ _ _ _ _ (by omega) (by omega)]
        exact ih.2.2.2 r (by omega) hlt

private noncomputable def outerPrefix (c : Polynomial ℤ) (n k : ℕ) :
    List (Polynomial ℤ) × List (Polynomial ℤ) :=
  let init := List.replicate n (1 : Polynomial ℤ)
  (List.range k).foldl
    (fun (st : List (Polynomial ℤ) × List (Polynomial ℤ)) i =>
      let v' := innerLoop c n i st.1
      let t' := st.2.set (i + 1) (v'.getD (i + 1) 0)
      (v', t'))
    (init, init)

private lemma outerPrefix_spec (c : Polynomial ℤ) (n : ℕ) :
    ∀ k : ℕ, k < n →
      (outerPrefix c n k).1.length = n ∧
      (outerPrefix c n k).2.length = n ∧
      (∀ d, k + d < n → (outerPrefix c n k).1.getD (k + d) 0 = U c k d) ∧
      (∀ idx, idx ≤ k → (outerPrefix c n k).2.getD idx 0 = U c idx 0)
  | 0, hk => by
      refine ⟨by simp [outerPrefix], by simp [outerPrefix], ?_, ?_⟩
      · intro d hd
        simp [outerPrefix, U, List.getD_eq_getElem?_getD, show d < n by omega]
      · intro idx hidx
        have h0 : idx = 0 := by omega
        subst h0
        simp [outerPrefix, U, List.getD_eq_getElem?_getD, hk]
  | k + 1, hk => by
      have ih := outerPrefix_spec c n k (by omega)
      set st := outerPrefix c n k
      have hstep : outerPrefix c n (k + 1) =
          (innerLoop c n k st.1, st.2.set (k + 1) ((innerLoop c n k st.1).getD (k + 1) 0)) := by
        simp only [outerPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          st]
      have hinner := innerPrefix_spec c n k st.1 ih.1 (n - (k + 1)) (by omega)
      have hinnerEq : innerPrefix c k (n - (k + 1)) st.1 = innerLoop c n k st.1 := rfl
      rw [hinnerEq] at hinner
      have hv' : ∀ d, k + 1 + d < n → (innerLoop c n k st.1).getD (k + 1 + d) 0 = U c (k + 1) d := by
        intro d hd
        have hr := hinner.2.2.1 (d + 1) (by omega) (by omega)
        have heq : k + (d + 1) = k + 1 + d := by omega
        rw [← heq, hr]
        simp only [U]
        rw [ih.2.2.1 (d + 1) (by omega)]
        congr 2
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : s < d + 1 := Finset.mem_range.mp hs
        rw [ih.2.2.1 s (by omega)]
      rw [hstep]
      refine ⟨hinner.1, by simp [ih.2.1], hv', ?_⟩
      intro idx hidx
      by_cases heq : idx = k + 1
      · subst heq
        rw [getD_set_self _ (k + 1) _ _ (by omega)]
        simpa using hv' 0 (by omega)
      · rw [getD_set_ne _ (k + 1) idx _ _ heq]
        exact ih.2.2.2 idx (by omega)

private lemma runAlgo_getD (c : Polynomial ℤ) (n idx : ℕ) (h : idx < n) :
    (runAlgo c n).getD idx 0 = U c idx 0 := by
  have hspec := outerPrefix_spec c n (n - 1) (by omega)
  exact hspec.2.2.2 idx (by omega)

theorem main_proof :
    ∀ (n idx : ℕ), idx < n →
      (algoOrig n).getD idx 0 = S (idx + 1) ∧
      (algoUpd1 n).getD idx 0 = R (idx + 1) := by
  intro n idx h
  constructor
  · change (runAlgo 1 n).getD idx 0 = S (idx + 1)
    rw [runAlgo_getD 1 n idx h, U_one_eq_Q, Q_one_eq_S_succ]
  · change (runAlgo Polynomial.X n).getD idx 0 = R (idx + 1)
    rw [runAlgo_getD Polynomial.X n idx h, U_X_eq_P, P_one_eq_R_succ]

end MO477465Proof

theorem OMA.solution : type_of% @OMA.S_mo_477465.main := MO477465Proof.main_proof
