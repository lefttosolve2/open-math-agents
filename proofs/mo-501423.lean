import OMAStatements.S_mo_501423
import Mathlib

namespace OMA.X_mo_501423
open OMA.S_mo_501423

abbrev Tup := Fin 4 → P3

noncomputable def refl (i : Fin 4) (V : Tup) : Tup :=
  Function.update V i ((2/3 : ℝ) • (∑ c, V c - V i) - V i)

lemma sum_update (V : Tup) (i : Fin 4) (t : P3) :
    ∑ c, Function.update V i t c = ∑ c, V c - V i + t := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ V (Finset.mem_univ i)]
  abel

lemma refl_refl (i : Fin 4) (V : Tup) : refl i (refl i V) = V := by
  funext a
  by_cases h : a = i
  · subst h
    simp only [refl, Function.update_self]
    rw [sum_update]
    module
  · simp [refl, Function.update_of_ne h]

noncomputable def app : List (Fin 4) → Tup → Tup
  | [], V => V
  | i :: z, V => app z (refl i V)

noncomputable def appR : List (Fin 4) → Tup → Tup
  | [], V => V
  | i :: z, V => refl i (appR z V)

lemma app_append (a b : List (Fin 4)) (V : Tup) : app (a ++ b) V = app b (app a V) := by
  induction a generalizing V with
  | nil => rfl
  | cons i a ih => simp [app, ih]

lemma appR_append (a b : List (Fin 4)) (V : Tup) : appR (a ++ b) V = appR a (appR b V) := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [appR, ih]

lemma app_reverse (w : List (Fin 4)) (V : Tup) : app w.reverse (app w V) = V := by
  induction w generalizing V with
  | nil => rfl
  | cons i w ih =>
    simp only [app, List.reverse_cons, app_append, ih]
    simp [app, refl_refl]

lemma app_eq_appR (z : List (Fin 4)) (V : Tup) : app z V = appR z.reverse V := by
  induction z generalizing V with
  | nil => rfl
  | cons i z ih =>
    simp only [app, ih, List.reverse_cons, appR_append]
    rfl

def AffInd (W : Tup) : Prop :=
  ∀ c : Fin 4 → ℝ, ∑ b, c b = 0 → ∑ b, c b • W b = 0 → ∀ b, c b = 0

lemma sum_smul_update (W : Tup) (c : Fin 4 → ℝ) (i : Fin 4) (t : P3) :
    ∑ b, c b • Function.update W i t b = ∑ b, c b • W b + c i • (t - W i) := by
  have : ∀ b, c b • Function.update W i t b = c b • W b +
      (if b = i then c b • (t - W b) else 0) := by
    intro b
    by_cases h : b = i
    · subst h; simp only [Function.update_self, if_true]; module
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma affInd_refl (W : Tup) (hW : AffInd W) (i : Fin 4) : AffInd (refl i W) := by
  intro c hc hs
  let c' : Fin 4 → ℝ := fun b => if b = i then -c i else c b + (2/3) * c i
  have hc' : ∑ b, c' b = 0 := by
    have : ∀ b, c' b = c b + (if b = i then -2 * c i else (2/3) * c i) := by
      intro b; by_cases h : b = i
      · subst h; simp [c']; ring
      · simp [c', h]
    simp only [this, Finset.sum_add_distrib, hc]
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp <;> ring
  have hs' : ∑ b, c' b • W b = 0 := by
    rw [← hs, refl, sum_smul_update]
    have : ∀ b, c' b • W b = c b • W b + (if b = i then (-2 * c i) • W b
        else ((2/3) * c i) • W b) := by
      intro b; by_cases h : b = i
      · subst h; simp [c']; module
      · simp [c', h]; module
    simp only [this, Finset.sum_add_distrib]
    congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases i <;> simp <;> module
  have h0 := hW c' hc' hs'
  have hi : c i = 0 := by have := h0 i; simp [c'] at this; exact this
  intro b
  by_cases h : b = i
  · subst h; exact hi
  · have := h0 b; simp [c', h, hi] at this; exact this

lemma affInd_app (w : List (Fin 4)) (W : Tup) (hW : AffInd W) : AffInd (app w W) := by
  induction w generalizing W with
  | nil => exact hW
  | cons i w ih => exact ih _ (affInd_refl W hW i)

lemma affInd_inj (W : Tup) (hW : AffInd W) : Function.Injective W := by
  intro a b hab
  by_contra hne
  have := hW (fun x => if x = a then 1 else if x = b then -1 else 0) ?_ ?_ a
  · simp at this
  · rw [Fin.sum_univ_four]; fin_cases a <;> fin_cases b <;> simp_all
  · rw [Fin.sum_univ_four]; fin_cases a <;> fin_cases b <;> simp_all

def N : List (Fin 4) → Fin 4 → Fin 4 → ℤ
  | [], a, b => if a = b then 1 else 0
  | i :: z, a, b => if a = i then 2 * (∑ c, N z c b - N z i b) - 3 * N z i b else 3 * N z a b

lemma N_spec (z : List (Fin 4)) (W : Tup) : ∀ a,
    ((3:ℝ) ^ z.length) • appR z W a = ∑ b, ((N z a b : ℤ) : ℝ) • W b := by
  induction z with
  | nil => intro a; simp [appR, N]
  | cons i z ih =>
    intro a
    by_cases h : a = i
    · subst h
      simp only [appR, refl, Function.update_self, List.length_cons]
      have L : ((3:ℝ) ^ (z.length + 1)) • ((2/3 : ℝ) • (∑ c, appR z W c - appR z W a) - appR z W a)
          = (2:ℝ) • ∑ c, ((3:ℝ) ^ z.length • appR z W c) - (5:ℝ) • ((3:ℝ) ^ z.length • appR z W a) := by
        rw [← Finset.smul_sum, pow_succ]; module
      rw [L]
      simp only [ih]
      rw [Finset.sum_comm, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [N, if_true]
      push_cast
      rw [← Finset.sum_smul]
      module
    · simp only [appR, refl, Function.update_of_ne h, List.length_cons, N, if_neg h, pow_succ]
      rw [mul_comm, mul_smul, ih]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast; rw [mul_smul]

lemma N_row (z : List (Fin 4)) : ∀ a, ∑ b, N z a b = 3 ^ z.length := by
  induction z with
  | nil => intro a; simp [N]
  | cons i z ih =>
    intro a
    by_cases h : a = i
    · subst h
      simp only [N, if_true, List.length_cons]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_comm, ih]
      simp [ih, pow_succ]; ring
    · simp only [N, if_neg h, List.length_cons, ← Finset.mul_sum, ih, pow_succ]; ring

lemma two_mul_ne (x : ZMod 3) (hx : x ≠ 0) : 2 * x ≠ 0 := by
  revert hx; revert x; decide

lemma N_mod (z : List (Fin 4)) : ∀ i, (i :: z).IsChain (· ≠ ·) →
    (∀ a, a ≠ i → ∀ b, ((N (i :: z) a b : ℤ) : ZMod 3) = 0) ∧
    ∃ b, ((N (i :: z) i b : ℤ) : ZMod 3) ≠ 0 := by
  induction z with
  | nil =>
    intro i _
    refine ⟨fun a ha b => ?_, ⟨i + 1, ?_⟩⟩
    · simp only [N, if_neg ha]; push_cast
      rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
    · simp only [N, if_true]
      have h1 : i ≠ i + 1 := by fin_cases i <;> decide
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, if_neg h1]
      decide
  | cons j z ih =>
    intro i hc
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hij, hc'⟩ := hc
    obtain ⟨h1, b, hb⟩ := ih j hc'
    refine ⟨fun a ha b' => ?_, ⟨b, ?_⟩⟩
    · simp only [N, if_neg ha]; push_cast
      rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
    · have e : ((N (i :: j :: z) i b : ℤ) : ZMod 3) = 2 * ((N (j :: z) j b : ℤ) : ZMod 3) := by
        rw [N.eq_2, if_pos rfl]
        push_cast
        rw [Finset.sum_eq_single j (fun c _ hc => h1 c hc b) (by simp), h1 i hij b]
        rw [show (3 : ZMod 3) = 0 from rfl]; ring
      rw [e]; exact two_mul_ne _ hb

lemma C_R (z : List (Fin 4)) (i : Fin 4) (hz : (i :: z).IsChain (· ≠ ·)) (W : Tup)
    (hW : AffInd W) : ∑ a, appR (i :: z) W a ≠ ∑ a, W a := by
  intro heq
  have h1 : ∑ b, ((∑ a, N (i :: z) a b : ℤ) : ℝ) • W b = ((3:ℝ) ^ (i :: z).length) • ∑ a, W a := by
    rw [← heq, Finset.smul_sum]
    simp only [N_spec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; rw [Finset.sum_smul]
  have hcol := hW (fun b => ((∑ a, N (i :: z) a b : ℤ) : ℝ) - (3:ℝ) ^ (i :: z).length) ?_ ?_
  · obtain ⟨h0, b, hb⟩ := N_mod z i hz
    have e1 : ((∑ a, N (i :: z) a b : ℤ) : ℝ) = (3:ℝ) ^ (i :: z).length := by linarith [hcol b]
    have e2 : (∑ a, N (i :: z) a b : ℤ) = 3 ^ (i :: z).length := by exact_mod_cast e1
    have e3 : ((∑ a, N (i :: z) a b : ℤ) : ZMod 3) = 0 := by
      rw [e2]; push_cast
      rw [show (3 : ZMod 3) = 0 from rfl, zero_pow (by simp)]
    push_cast at e3
    rw [Finset.sum_eq_single i (fun c _ hc => h0 c hc b) (by simp)] at e3
    exact hb e3
  · rw [Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_comm]
    simp only [← Int.cast_sum, N_row]
    simp
  · simp only [sub_smul, Finset.sum_sub_distrib, h1, Finset.smul_sum]
    simp

lemma chain_reverse (l : List (Fin 4)) (h : l.IsChain (· ≠ ·)) : l.reverse.IsChain (· ≠ ·) := by
  rw [List.isChain_reverse]; exact h.imp (fun a b h => Ne.symm h)

lemma C_app (z : List (Fin 4)) (hz : z.IsChain (· ≠ ·)) (hne : z ≠ []) (W : Tup)
    (hW : AffInd W) : ∑ a, app z W a ≠ ∑ a, W a := by
  rw [app_eq_appR]
  have hr := chain_reverse z hz
  obtain ⟨i, z', hz'⟩ : ∃ i z', z.reverse = i :: z' := by
    cases h : z.reverse with
    | nil => simp at h; exact absurd h hne
    | cons i z' => exact ⟨i, z', rfl⟩
  rw [hz'] at hr ⊢
  exact C_R z' i hr W hW

lemma B (w : List (Fin 4)) : ∀ (w' : List (Fin 4)) (V : Tup), AffInd V → w.IsChain (· ≠ ·) →
    w'.IsChain (· ≠ ·) → ∑ a, app w V a = ∑ a, app w' V a → app w V = app w' V := by
  induction w with
  | nil =>
    intro w' V hV _ hw' heq
    cases w' with
    | nil => rfl
    | cons j y => exact absurd heq.symm (C_app _ hw' (by simp) V hV)
  | cons i x ih =>
    intro w' V hV hw hw' heq
    cases w' with
    | nil => exact absurd heq (C_app _ hw (by simp) V hV)
    | cons j y =>
      by_cases hij : i = j
      · subst hij
        exact ih y (refl i V) (affInd_refl V hV i) hw.tail hw'.tail heq
      · exfalso
        have hz : ((i :: x).reverse ++ j :: y).IsChain (· ≠ ·) := by
          rw [List.isChain_append]
          refine ⟨chain_reverse _ hw, hw', ?_⟩
          intro a ha b hb
          simp at ha hb
          rw [← ha, ← hb]; exact hij
        have e : app ((i :: x).reverse ++ j :: y) (app (i :: x) V) = app (j :: y) V := by
          rw [app_append, app_reverse]
        have := C_app _ hz (by simp) (app (i :: x) V) (affInd_app (i :: x) V hV)
        rw [e] at this
        exact this heq.symm

lemma ip (x y o : P3) : inner ℝ (x - o) (y - o) = (dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2) / 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have : x - y = (x - o) - (y - o) := by abel
  rw [this, norm_sub_sq_real (x - o) (y - o)]; ring

lemma ip_self (x o : P3) : inner ℝ (x - o) (x - o) = dist x o ^ 2 := by
  rw [real_inner_self_eq_norm_sq, dist_eq_norm]

lemma G0 (V : Tup) (hV : ∀ a b, a ≠ b → dist (V a) (V b) = 1) : AffInd V := by
  intro c hc hs
  rw [Fin.sum_univ_four] at hc hs
  have E : c 1 • (V 1 - V 0) + c 2 • (V 2 - V 0) + c 3 • (V 3 - V 0) = 0 := by
    have h0 : c 0 = -(c 1 + c 2 + c 3) := by linarith
    rw [h0] at hs
    rw [← hs]; module
  have d : ∀ a b : Fin 4, a ≠ b → dist (V a) (V b) = 1 := hV
  have g : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → inner ℝ (V a - V 0) (V b - V 0) =
      if a = b then 1 else 1/2 := by
    intro a b ha hb
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, ip_self, d a 0 ha]; norm_num
    · rw [if_neg hab, ip, d a 0 ha, d b 0 hb, d a b hab]; norm_num
  have t : ∀ b : Fin 4, b ≠ 0 → c 1 * inner ℝ (V 1 - V 0) (V b - V 0) +
      c 2 * inner ℝ (V 2 - V 0) (V b - V 0) + c 3 * inner ℝ (V 3 - V 0) (V b - V 0) = 0 := by
    intro b _
    have := congrArg (fun v => inner ℝ v (V b - V 0)) E
    simpa [inner_add_left, inner_smul_left] using this
  have t1 := t 1 (by decide); have t2 := t 2 (by decide); have t3 := t 3 (by decide)
  simp only [g _ _ (by decide : (1:Fin 4) ≠ 0) (by decide : (1:Fin 4) ≠ 0),
    g _ _ (by decide : (2:Fin 4) ≠ 0) (by decide : (1:Fin 4) ≠ 0),
    g _ _ (by decide : (3:Fin 4) ≠ 0) (by decide : (1:Fin 4) ≠ 0),
    g _ _ (by decide : (1:Fin 4) ≠ 0) (by decide : (2:Fin 4) ≠ 0),
    g _ _ (by decide : (2:Fin 4) ≠ 0) (by decide : (2:Fin 4) ≠ 0),
    g _ _ (by decide : (3:Fin 4) ≠ 0) (by decide : (2:Fin 4) ≠ 0),
    g _ _ (by decide : (1:Fin 4) ≠ 0) (by decide : (3:Fin 4) ≠ 0),
    g _ _ (by decide : (2:Fin 4) ≠ 0) (by decide : (3:Fin 4) ≠ 0),
    g _ _ (by decide : (3:Fin 4) ≠ 0) (by decide : (3:Fin 4) ≠ 0)] at t1 t2 t3
  simp only [if_neg (show (2:Fin 4) ≠ 1 by decide), if_neg (show (3:Fin 4) ≠ 1 by decide),
    if_neg (show (1:Fin 4) ≠ 2 by decide), if_neg (show (3:Fin 4) ≠ 2 by decide),
    if_neg (show (1:Fin 4) ≠ 3 by decide), if_neg (show (2:Fin 4) ≠ 3 by decide), if_true] at t1 t2 t3
  have c1 : c 1 = 0 := by linarith
  have c2 : c 2 = 0 := by linarith
  have c3 : c 3 = 0 := by linarith
  have c0 : c 0 = 0 := by linarith
  intro b; fin_cases b <;> assumption

lemma G1 (q r s p t : P3) (hqr : dist r q = 1) (hqs : dist s q = 1) (hrs : dist r s = 1)
    (hpq : dist p q = 1) (hpr : dist p r = 1) (hps : dist p s = 1)
    (htq : dist t q = 1) (htr : dist t r = 1) (hts : dist t s = 1) (htp : t ≠ p) :
    t = (2/3 : ℝ) • (q + r + s) - p := by
  set u := r - q with hu
  set v := s - q with hv
  set x := p - q with hx
  set y := t - q with hy
  have uu : inner ℝ u u = 1 := by rw [hu, ip_self, hqr]; norm_num
  have vv : inner ℝ v v = 1 := by rw [hv, ip_self, hqs]; norm_num
  have uv : inner ℝ u v = 1/2 := by rw [hu, hv, ip, hqr, hqs, hrs]; norm_num
  have xx : inner ℝ x x = 1 := by rw [hx, ip_self, hpq]; norm_num
  have xu : inner ℝ x u = 1/2 := by rw [hx, hu, ip, hpq, hqr, hpr]; norm_num
  have xv : inner ℝ x v = 1/2 := by rw [hx, hv, ip, hpq, hqs, hps]; norm_num
  have yy : inner ℝ y y = 1 := by rw [hy, ip_self, htq]; norm_num
  have yu : inner ℝ y u = 1/2 := by rw [hy, hu, ip, htq, hqr, htr]; norm_num
  have yv : inner ℝ y v = 1/2 := by rw [hy, hv, ip, htq, hqs, hts]; norm_num
  have vu : inner ℝ v u = 1/2 := by rw [real_inner_comm]; exact uv
  have ux : inner ℝ u x = 1/2 := by rw [real_inner_comm]; exact xu
  have vx : inner ℝ v x = 1/2 := by rw [real_inner_comm]; exact xv
  set z := x - (1/3 : ℝ) • (u + v) with hz
  set w := y - (1/3 : ℝ) • (u + v) with hw
  have zu : inner ℝ z u = 0 := by
    simp only [hz, inner_sub_left, inner_smul_left, inner_add_left, xu, uu, vu]; norm_num
  have zv : inner ℝ z v = 0 := by
    simp only [hz, inner_sub_left, inner_smul_left, inner_add_left, xv, uv, vv]; norm_num
  have wu : inner ℝ w u = 0 := by
    simp only [hw, inner_sub_left, inner_smul_left, inner_add_left, yu, uu, vu]; norm_num
  have wv : inner ℝ w v = 0 := by
    simp only [hw, inner_sub_left, inner_smul_left, inner_add_left, yv, uv, vv]; norm_num
  have zz : inner ℝ z z = 2/3 := by
    simp only [hz, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, xx, xu, xv, ux, vx, uu, uv, vu, vv]; norm_num
  have ww : inner ℝ w w = 2/3 := by
    have yu' : inner ℝ u y = 1/2 := by rw [real_inner_comm]; exact yu
    have yv' : inner ℝ v y = 1/2 := by rw [real_inner_comm]; exact yv
    simp only [hw, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, yy, yu, yv, yu', yv', uu, uv, vu, vv]; norm_num
  have uz : inner ℝ u z = 0 := by rw [real_inner_comm]; exact zu
  have vz : inner ℝ v z = 0 := by rw [real_inner_comm]; exact zv
  have hli : LinearIndependent ℝ ![u, v, z] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have e1 := congrArg (fun a => inner ℝ a u) hg
    have e2 := congrArg (fun a => inner ℝ a v) hg
    have e3 := congrArg (fun a => inner ℝ a z) hg
    simp only [inner_add_left, inner_smul_left, inner_zero_left, uu, vu, zu, uv, vv, zv,
      uz, vz, zz, RCLike.conj_to_real] at e1 e2 e3
    have g2 : g 2 = 0 := by linarith
    have g0 : g 0 = 0 := by linarith
    have g1 : g 1 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hmem : w ∈ Submodule.span ℝ (Set.range ![u, v, z]) := by rw [hsp]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have e1 := congrArg (fun a => inner ℝ a u) hg
  have e2 := congrArg (fun a => inner ℝ a v) hg
  have e3 := congrArg (fun a => inner ℝ a w) hg
  have wz : inner ℝ z w = g 2 * (2/3) := by
    have := congrArg (fun a => inner ℝ z a) hg
    simp only [inner_add_right, inner_smul_right, zu, zv, zz, real_inner_comm z u,
      real_inner_comm z v] at this
    rw [← this]; ring
  simp only [inner_add_left, inner_smul_left, uu, vu, zu, uv, vv, zv, wu, wv, ww,
    RCLike.conj_to_real] at e1 e2 e3
  have g0 : g 0 = 0 := by linarith
  have g1 : g 1 = 0 := by linarith
  rw [g0, g1] at hg e3
  rw [real_inner_comm, wz] at e3
  have hg2 : g 2 = 1 ∨ g 2 = -1 := by
    have : (g 2 - 1) * (g 2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hg2 with h | h
  · exfalso; apply htp
    rw [h] at hg
    simp at hg
    have : y = x := by rw [hw, hz] at hg; linear_combination (norm := module) -hg
    rw [hy, hx] at this; linear_combination (norm := module) this
  · rw [h] at hg
    simp at hg
    have : y = (2/3 : ℝ) • (u + v) - x := by rw [hw, hz] at hg; linear_combination (norm := module) -hg
    rw [hy, hu, hv, hx] at this
    linear_combination (norm := module) this

lemma G1' (V : Tup) (hV : ∀ a b, a ≠ b → dist (V a) (V b) = 1) (i : Fin 4) (t : P3)
    (ht : ∀ c, c ≠ i → dist t (V c) = 1) (htp : t ≠ V i) :
    t = (2/3 : ℝ) • (∑ c, V c - V i) - V i := by
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  · have e := G1 (V 1) (V 2) (V 3) (V 0) t (hV 2 1 (by decide)) (hV 3 1 (by decide))
      (hV 2 3 (by decide)) (hV 0 1 (by decide)) (hV 0 2 (by decide)) (hV 0 3 (by decide))
      (ht 1 (by decide)) (ht 2 (by decide)) (ht 3 (by decide)) htp
    rw [e, Fin.sum_univ_four]; module
  · have e := G1 (V 0) (V 2) (V 3) (V 1) t (hV 2 0 (by decide)) (hV 3 0 (by decide))
      (hV 2 3 (by decide)) (hV 1 0 (by decide)) (hV 1 2 (by decide)) (hV 1 3 (by decide))
      (ht 0 (by decide)) (ht 2 (by decide)) (ht 3 (by decide)) htp
    rw [e, Fin.sum_univ_four]; module
  · have e := G1 (V 0) (V 1) (V 3) (V 2) t (hV 1 0 (by decide)) (hV 3 0 (by decide))
      (hV 1 3 (by decide)) (hV 2 0 (by decide)) (hV 2 1 (by decide)) (hV 2 3 (by decide))
      (ht 0 (by decide)) (ht 1 (by decide)) (ht 3 (by decide)) htp
    rw [e, Fin.sum_univ_four]; module
  · have e := G1 (V 0) (V 1) (V 2) (V 3) t (hV 1 0 (by decide)) (hV 2 0 (by decide))
      (hV 1 2 (by decide)) (hV 3 0 (by decide)) (hV 3 1 (by decide)) (hV 3 2 (by decide))
      (ht 0 (by decide)) (ht 1 (by decide)) (ht 2 (by decide)) htp
    rw [e, Fin.sum_univ_four]; module

lemma G2 (V : Tup) (hinj : Function.Injective V) (S₂ : Finset P3)
    (h : Stack (Finset.univ.image V) S₂) : ∃ i, S₂ = Finset.univ.image (refl i V) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd1 : ((Finset.univ.image V) \ S₂).card = 1 := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ.image V) S₂
    have := h1.1; omega
  have hd2 : (S₂ \ (Finset.univ.image V)).card = 1 := by
    have := Finset.card_sdiff_add_card_inter S₂ (Finset.univ.image V)
    rw [Finset.inter_comm] at this
    have := h2.1; omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hd1
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hd2
  have hpm : p ∈ (Finset.univ.image V) \ S₂ := by rw [hp]; exact Finset.mem_singleton_self p
  have htm : t ∈ S₂ \ (Finset.univ.image V) := by rw [ht]; exact Finset.mem_singleton_self t
  rw [Finset.mem_sdiff] at hpm htm
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hpm.1
  have hVunit : ∀ a b, a ≠ b → dist (V a) (V b) = 1 := fun a b hab =>
    h1.2 _ (Finset.mem_image_of_mem V (Finset.mem_univ a)) _
      (Finset.mem_image_of_mem V (Finset.mem_univ b)) (hinj.ne hab)
  have hin : ∀ c, c ≠ i → V c ∈ S₂ := by
    intro c hc
    by_contra hn
    have : V c ∈ (Finset.univ.image V) \ S₂ :=
      Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem V (Finset.mem_univ c), hn⟩
    rw [hp, Finset.mem_singleton, ← hi] at this
    exact hc (hinj this)
  have htd : ∀ c, c ≠ i → dist t (V c) = 1 := by
    intro c hc
    refine h2.2 _ htm.1 _ (hin c hc) ?_
    intro e; apply htm.2; rw [e]; exact Finset.mem_image_of_mem V (Finset.mem_univ c)
  have htp : t ≠ V i := by
    intro e; apply htm.2; rw [e]; exact Finset.mem_image_of_mem V (Finset.mem_univ i)
  have ht' := G1' V hVunit i t htd htp
  refine ⟨i, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hx1 : x ∈ Finset.univ.image V
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx1
      have hai : a ≠ i := by
        intro e; rw [e, hi] at hx; exact hpm.2 hx
      exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, by simp [refl, Function.update_of_ne hai]⟩
    · have : x ∈ S₂ \ (Finset.univ.image V) := Finset.mem_sdiff.2 ⟨hx, hx1⟩
      rw [ht, Finset.mem_singleton] at this
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, by simp [refl, this, ht']⟩
  · intro hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    by_cases hai : a = i
    · subst hai
      simp only [refl, Function.update_self]
      rw [← ht']; exact htm.1
    · simp only [refl, Function.update_of_ne hai]
      exact hin a hai

lemma reach (V₀ : Tup) (hV₀ : AffInd V₀) (S : Finset P3)
    (h : Relation.ReflTransGen Stack (Finset.univ.image V₀) S) :
    ∃ w : List (Fin 4), w.IsChain (· ≠ ·) ∧ S = Finset.univ.image (app w V₀) := by
  induction h with
  | refl => exact ⟨[], List.IsChain.nil, rfl⟩
  | tail _ hst ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨i, hi⟩ := G2 (app w V₀) (affInd_inj _ (affInd_app w V₀ hV₀)) _ hst
    by_cases hl : w.getLast? = some i
    · have hsplit : w.dropLast ++ [i] = w := List.dropLast_append_getLast? i hl
      have hw' : (w.dropLast ++ [i]).IsChain (· ≠ ·) := by rw [hsplit]; exact hw
      rw [List.isChain_append] at hw'
      refine ⟨w.dropLast, hw'.1, ?_⟩
      rw [hi]
      conv_lhs => rw [← hsplit, app_append]
      show Finset.univ.image (refl i (refl i (app w.dropLast V₀))) = _
      rw [refl_refl]
    · refine ⟨w ++ [i], ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hw, List.isChain_singleton i, ?_⟩
        intro a ha b hb
        simp at hb; subst hb
        intro e; subst e
        exact hl (Option.mem_def.1 ha)
      · rw [hi, app_append]; rfl

end OMA.X_mo_501423

open OMA.S_mo_501423 in
theorem OMA.solution : type_of% @OMA.S_mo_501423.main := by
  intro T₀ hT S S' hS hS' hb
  let e := T₀.equivFinOfCardEq hT.1
  let V₀ : OMA.X_mo_501423.Tup := fun a => (e.symm a : P3)
  have hinj : Function.Injective V₀ := fun a b h => e.symm.injective (Subtype.ext h)
  have himg : Finset.univ.image V₀ = T₀ := by
    ext x
    constructor
    · intro hx; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact (e.symm a).2
    · intro hx; exact Finset.mem_image.2 ⟨e ⟨x, hx⟩, Finset.mem_univ _, by simp [V₀]⟩
  have hA : OMA.X_mo_501423.AffInd V₀ := OMA.X_mo_501423.G0 V₀ fun a b hab =>
    hT.2 _ (e.symm a).2 _ (e.symm b).2 (hinj.ne hab)
  rw [← himg] at hS hS'
  obtain ⟨w, hw, rfl⟩ := OMA.X_mo_501423.reach V₀ hA S hS
  obtain ⟨w', hw', rfl⟩ := OMA.X_mo_501423.reach V₀ hA S' hS'
  have bary : ∀ W : OMA.X_mo_501423.Tup, Function.Injective W →
      barycenter (Finset.univ.image W) = (1/4 : ℝ) • ∑ a, W a := by
    intro W hW
    unfold barycenter
    rw [Finset.sum_image (fun a _ b _ h => hW h)]
  rw [bary _ (OMA.X_mo_501423.affInd_inj _ (OMA.X_mo_501423.affInd_app w V₀ hA)),
    bary _ (OMA.X_mo_501423.affInd_inj _ (OMA.X_mo_501423.affInd_app w' V₀ hA))] at hb
  have hsum : ∑ a, OMA.X_mo_501423.app w V₀ a = ∑ a, OMA.X_mo_501423.app w' V₀ a := by
    have := congrArg (fun v => (4 : ℝ) • v) hb
    simpa [smul_smul] using this
  rw [OMA.X_mo_501423.B w w' V₀ hA hw hw' hsum]

