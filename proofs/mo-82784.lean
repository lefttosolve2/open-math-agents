import OMAStatements.S_mo_82784
import Mathlib

/-!
Disproof of MathOverflow 82784 as stated: `δ_n` need not converge to a `δ` for which the limit
is `δ`-connected.

Take `X = ℕ`, the limit metric `d i j = |i - j|`, and `d_n i j = |q_n i - q_n j|` with points
`q_n = 0, 1/(n+2), 1, 2, 3, …`. Both are locally finite metrics.
- *Gromov–Hausdorff.* The correspondence `i ↦ i - 1` has distortion `≤ 2/(n+2)`, so
  `d_n → d`.
- *The `R`'s of `d_n`.* Every `R_x` lies in `[1/(n+2), 1]`, with `R_0 = 1/(n+2)` and `R_3 = 1`.
  So `(ℕ, d_n)` is `δ_n`-connected for `δ_n = 1 - 1/(n+2)`. The chains of consecutive integers
  work both for `d_n` and for the mixed condition with steps measured by `d`.
- *The limit.* `δ_n → 1`. But every `R_x` of `d` equals `1`, so `d` is only `0`-connected.
-/

open OMA.S_mo_82784
open Filter Topology

namespace OMA.P82784

/-- The positions `0, 1/(n+2), 1, 2, 3, …`. -/
noncomputable def q (n : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 / ((n : ℝ) + 2) else (k : ℝ) - 1

noncomputable def dn (n : ℕ) (x y : ℕ) : ℝ := |q n x - q n y|

noncomputable def d (x y : ℕ) : ℝ := |(x : ℝ) - y|

noncomputable def δn (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma e_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity

lemma e_le_half (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma q0 (n : ℕ) : q n 0 = 0 := by simp [q]
lemma q1 (n : ℕ) : q n 1 = 1 / ((n : ℝ) + 2) := by simp [q]
lemma qss (n k : ℕ) : q n (k + 2) = (k : ℝ) + 1 := by
  simp only [q, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, if_false]
  push_cast; ring

lemma gap (n k : ℕ) : 1 / ((n : ℝ) + 2) ≤ q n (k + 1) - q n k ∧ q n (k + 1) - q n k ≤ 1 := by
  have h1 := e_pos n
  have h2 := e_le_half n
  rcases k with _ | _ | k
  · rw [q1, q0]; constructor <;> linarith
  · rw [qss n 0, q1]; push_cast; constructor <;> linarith
  · rw [show k + 1 + 1 + 1 = (k + 1) + 2 by ring, qss, qss]; push_cast
    constructor <;> linarith

lemma q_strictMono (n : ℕ) : StrictMono (q n) :=
  strictMono_nat_of_lt_succ fun k => by linarith [(gap n k).1, e_pos n]

lemma q_ge (n y : ℕ) : (y : ℝ) - 1 ≤ q n y := by
  rcases y with _ | _ | y
  · rw [q0]; norm_num
  · rw [q1]; have := e_pos n; push_cast; linarith
  · rw [qss]; push_cast; linarith

lemma q_close (n x : ℕ) : |q n x - ((x - 1 : ℕ) : ℝ)| ≤ 1 / ((n : ℝ) + 2) := by
  have := e_pos n
  rcases x with _ | _ | x
  · rw [q0]; simp; linarith
  · rw [q1, show (1 - 1 : ℕ) = 0 from rfl, Nat.cast_zero, sub_zero, abs_of_pos this]
  · rw [qss, show x + 2 - 1 = x + 1 by omega]; push_cast; simp; linarith

/-- Generic facts about metrics `|f x - f y|`. -/
lemma isMetric_of (f : ℕ → ℝ) (hf : Function.Injective f) :
    IsMetric (fun x y => |f x - f y|) := by
  refine ⟨fun x y => ?_, fun x y => abs_sub_comm _ _, fun x y z => abs_sub_le _ _ _⟩
  rw [abs_eq_zero, sub_eq_zero]
  exact ⟨fun h => hf h, fun h => h ▸ rfl⟩

lemma locFin_of (f : ℕ → ℝ) (hf : ∀ y : ℕ, (y : ℝ) - 1 ≤ f y) :
    LocallyFinite (fun x y => |f x - f y|) := by
  intro x r
  refine (Set.finite_le_nat ⌈f x + r + 1⌉₊).subset fun y hy => ?_
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have h1 := (abs_le.mp hy).1
  have h2 := hf y
  have h3 : (y : ℝ) ≤ f x + r + 1 := by linarith
  exact_mod_cast le_trans h3 (Nat.le_ceil _)

lemma rad_eq {D : ℕ → ℕ → ℝ} {x : ℕ} {m : ℝ} (hlow : ∀ y, y ≠ x → m ≤ D x y) (y0 : ℕ)
    (hy0 : y0 ≠ x) (hval : D x y0 = m) : rad D x = m := by
  have hS : {r : ℝ | ∃ y, y ≠ x ∧ D x y ≤ r} = Set.Ici m := by
    ext r
    constructor
    · rintro ⟨y, hy, hr⟩; exact le_trans (hlow y hy) hr
    · intro hr; exact ⟨y0, hy0, by rw [hval]; exact hr⟩
  unfold rad
  rw [hS, csInf_Ici]

lemma rad_bounds {D : ℕ → ℕ → ℝ} {x : ℕ} {m M : ℝ} (hlow : ∀ y, y ≠ x → m ≤ D x y) (y0 : ℕ)
    (hy0 : y0 ≠ x) (hup : D x y0 ≤ M) : m ≤ rad D x ∧ rad D x ≤ M := by
  have hne : {r : ℝ | ∃ y, y ≠ x ∧ D x y ≤ r}.Nonempty := ⟨D x y0, y0, hy0, le_rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ y, y ≠ x ∧ D x y ≤ r} :=
    ⟨m, fun r ⟨y, hy, hr⟩ => le_trans (hlow y hy) hr⟩
  exact ⟨le_csInf hne fun r ⟨y, hy, hr⟩ => le_trans (hlow y hy) hr,
    csInf_le hbdd ⟨y0, hy0, hup⟩⟩

lemma sep (n : ℕ) {x y : ℕ} (h : y ≠ x) : 1 / ((n : ℝ) + 2) ≤ dn n x y := by
  have he := e_pos n
  unfold dn
  rcases lt_or_gt_of_ne h with hxy | hxy
  · have hm := (q_strictMono n).monotone (Nat.succ_le_of_lt hxy)
    have g := (gap n y).1
    rw [abs_of_pos (by linarith)]
    linarith
  · have hm := (q_strictMono n).monotone (Nat.succ_le_of_lt hxy)
    have g := (gap n x).1
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith

lemma step_le (n k : ℕ) : dn n (k + 1) k ≤ 1 := by
  have g := gap n k
  unfold dn
  rw [abs_of_pos (by linarith [e_pos n])]
  exact g.2

lemma radn_bounds (n x : ℕ) : 1 / ((n : ℝ) + 2) ≤ rad (dn n) x ∧ rad (dn n) x ≤ 1 :=
  rad_bounds (fun y hy => sep n hy) (x + 1) (by omega)
    (by rw [show dn n x (x + 1) = dn n (x + 1) x from abs_sub_comm _ _]; exact step_le n x)

lemma radn0 (n : ℕ) : rad (dn n) 0 = 1 / ((n : ℝ) + 2) :=
  rad_eq (fun y hy => sep n hy) 1 (by omega)
    (by unfold dn; rw [q0, q1, zero_sub, abs_neg, abs_of_pos (e_pos n)])

lemma radn3 (n : ℕ) : rad (dn n) 3 = 1 := by
  have q2 : q n 2 = 1 := by rw [qss n 0]; norm_num
  have q3 : q n 3 = 2 := by rw [qss n 1]; norm_num
  have q4 : q n 4 = 3 := by rw [qss n 2]; norm_num
  refine rad_eq (fun y hy => ?_) 4 (by omega) (by unfold dn; rw [q3, q4]; norm_num)
  unfold dn
  rw [q3]
  rcases lt_or_gt_of_ne hy with h | h
  · have hm := (q_strictMono n).monotone (show y ≤ 2 by omega)
    rw [q2] at hm
    rw [abs_of_pos (by linarith)]
    linarith
  · have hm := (q_strictMono n).monotone (show 4 ≤ y by omega)
    rw [q4] at hm
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith

lemma rad_d (x : ℕ) : rad d x = 1 := by
  refine rad_eq (fun y hy => ?_) (x + 1) (by omega) (by unfold d; push_cast; norm_num)
  unfold d
  rcases lt_or_gt_of_ne hy with h | h
  · have : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith

lemma chains_of (ds D : ℕ → ℕ → ℝ) (δ B : ℝ) (hsymm : ∀ x y, ds x y = ds y x)
    (hstep : ∀ k, ds (k + 1) k ≤ B) (hrad : ∀ x, B ≤ rad D x + δ) : Chains ds D δ := by
  intro x y
  rcases le_total x y with hxy | hxy
  · refine ⟨y - x, fun i => x + i, by simp, by simp; omega, fun i _ => ?_⟩
    show ds (x + (i + 1)) (x + i) ≤ min (rad D (x + (i + 1)) + δ) (rad D (x + i) + δ)
    rw [show x + (i + 1) = x + i + 1 by ring]
    exact le_min ((hstep _).trans (hrad _)) ((hstep _).trans (hrad _))
  · refine ⟨x - y, fun i => x - i, by simp, by simp; omega, fun i hi => ?_⟩
    show ds (x - (i + 1)) (x - i) ≤ min (rad D (x - (i + 1)) + δ) (rad D (x - i) + δ)
    have hk : x - i = (x - (i + 1)) + 1 := by omega
    rw [hk, hsymm]
    exact le_min ((hstep _).trans (hrad _)) ((hstep _).trans (hrad _))

lemma hrad_n (n x : ℕ) : (1 : ℝ) ≤ rad (dn n) x + δn n := by
  have := (radn_bounds n x).1
  unfold δn
  linarith

lemma deltaConn_n (n : ℕ) : DeltaConnected (dn n) (δn n) := by
  have he := e_pos n
  have hh := e_le_half n
  refine ⟨by unfold δn; linarith, fun x y => ?_, fun δ' _ hδ' => ?_, ?_⟩
  · have hx := radn_bounds n x
    have hy := radn_bounds n y
    unfold δn
    rw [abs_le]
    constructor <;> linarith
  · have h := hδ' 3 0
    rw [radn3, radn0, abs_of_pos (by linarith)] at h
    unfold δn
    exact h
  · exact chains_of _ _ _ 1 (fun x y => abs_sub_comm _ _) (step_le n) (hrad_n n)

lemma chains_mixed (n : ℕ) : Chains d (dn n) (δn n) :=
  chains_of _ _ _ 1 (fun x y => abs_sub_comm _ _)
    (fun k => by unfold d; push_cast; norm_num) (hrad_n n)

lemma gh : GHTendsto dn d := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun n hn => ⟨fun x y => y = x - 1, fun x => ⟨x - 1, rfl⟩,
    fun y => ⟨y + 1, by simp⟩, ?_⟩⟩
  rintro x y x' y' rfl rfl
  have h1 := q_close n x
  have h2 := q_close n x'
  have hbound : 2 / ((n : ℝ) + 2) ≤ ε := by
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hε] at hN
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold dn d
  calc abs (|q n x - q n x'| - |((x - 1 : ℕ) : ℝ) - ((x' - 1 : ℕ) : ℝ)|)
      ≤ |(q n x - q n x') - (((x - 1 : ℕ) : ℝ) - ((x' - 1 : ℕ) : ℝ))| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = |(q n x - ((x - 1 : ℕ) : ℝ)) - (q n x' - ((x' - 1 : ℕ) : ℝ))| := by ring_nf
    _ ≤ |q n x - ((x - 1 : ℕ) : ℝ)| + |q n x' - ((x' - 1 : ℕ) : ℝ)| := abs_sub _ _
    _ ≤ 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) := add_le_add h1 h2
    _ = 2 / ((n : ℝ) + 2) := by ring
    _ ≤ ε := hbound

lemma δn_lim : Tendsto δn atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    ring_nf
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at this
  exact this

end OMA.P82784

open OMA.P82784 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82784.main) := by
  intro h
  obtain ⟨δ, hδ, hdc⟩ := h ℕ dn d δn
    (fun n => isMetric_of (q n) (q_strictMono n).injective)
    (isMetric_of (fun x : ℕ => (x : ℝ)) Nat.cast_injective)
    (fun n => locFin_of (q n) (q_ge n))
    (locFin_of (fun x : ℕ => (x : ℝ)) (fun y => by show (y : ℝ) - 1 ≤ y; linarith))
    deltaConn_n chains_mixed gh
  have h1 : δ = 1 := tendsto_nhds_unique hδ δn_lim
  have h0 : δ ≤ 0 := hdc.2.2.1 0 le_rfl (fun x y => by rw [rad_d x, rad_d y, sub_self, abs_zero])
  linarith
