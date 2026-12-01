import OMAStatements.S_mo_488758

/-!
Pumping. Terms of bounded depth are finitely many, so some term `t` with `eval x t = m` has depth
at least `|M|`. Follow a longest branch of `t`: it writes `t = plug L u` where `L` is a list of
`depth t` one-step contexts. By the pigeonhole principle two prefixes of `L` give the same value
in `M`, so `L = L1 ++ D ++ L3` with `D` nonempty and
`eval x (plug D v) = eval x v` for `v = plug L1 u`. The terms `t k = plug L3 ((plug D)^[k] v)`
all evaluate to `m`, and their numbers of leaves are `A + k c` with `c ≥ 1`.

Take `N = ℤ/2c` (written multiplicatively) and `y` the generator: `eval y` is the number of leaves
modulo `2c`. The terms `t (2k)` have value `A` and the terms `t (2k+1)` have value `A + c ≠ A`.
-/

open OMA.S_mo_488758

namespace MO488758

/-- Terms. -/
abbrev T : Type := FreeMagma Unit

/-- Number of leaves. -/
def leaves : T → ℕ
  | FreeMagma.of _ => 1
  | FreeMagma.mul a b => leaves a + leaves b

/-- Depth. -/
def depth : T → ℕ
  | FreeMagma.of _ => 0
  | FreeMagma.mul a b => max (depth a) (depth b) + 1

/-- A one-step context: multiply by a sibling on the left (`true`) or on the right (`false`). -/
def app (s : Bool × T) (t : T) : T := if s.1 then s.2 * t else t * s.2

/-- Apply a list of one-step contexts, innermost first. -/
def plug : List (Bool × T) → T → T
  | [], t => t
  | s :: L, t => plug L (app s t)

/-- Number of leaves added by a context. -/
def wl : List (Bool × T) → ℕ
  | [] => 0
  | s :: L => leaves s.2 + wl L

theorem leaves_pos (t : T) : 0 < leaves t := by
  induction t with
  | of a => exact Nat.one_pos
  | mul a b iha _ => exact Nat.add_pos_left iha _

theorem plug_append (L1 L2 : List (Bool × T)) (t : T) :
    plug (L1 ++ L2) t = plug L2 (plug L1 t) := by
  induction L1 generalizing t with
  | nil => rfl
  | cons s L ih => exact ih (app s t)

theorem leaves_app (s : Bool × T) (t : T) : leaves (app s t) = leaves t + leaves s.2 := by
  unfold app
  split_ifs
  · exact Nat.add_comm _ _
  · rfl

theorem leaves_plug (L : List (Bool × T)) (t : T) : leaves (plug L t) = leaves t + wl L := by
  induction L generalizing t with
  | nil => rfl
  | cons s L ih =>
    show leaves (plug L (app s t)) = leaves t + (leaves s.2 + wl L)
    rw [ih, leaves_app, Nat.add_assoc]

theorem wl_pos (L : List (Bool × T)) (h : L ≠ []) : 0 < wl L := by
  cases L with
  | nil => exact absurd rfl h
  | cons s L => exact Nat.add_pos_left (leaves_pos s.2) _

theorem eval_mul {M : Type} [Mul M] (x : M) (a b : T) :
    eval x (a * b) = eval x a * eval x b :=
  map_mul (FreeMagma.lift fun _ => x) a b

theorem eval_app_congr {M : Type} [Mul M] (x : M) (s : Bool × T) {t t2 : T}
    (h : eval x t = eval x t2) : eval x (app s t) = eval x (app s t2) := by
  unfold app
  split_ifs
  · rw [eval_mul, eval_mul, h]
  · rw [eval_mul, eval_mul, h]

theorem eval_plug_congr {M : Type} [Mul M] (x : M) (L : List (Bool × T)) {t t2 : T}
    (h : eval x t = eval x t2) : eval x (plug L t) = eval x (plug L t2) := by
  induction L generalizing t t2 with
  | nil => exact h
  | cons s L ih => exact ih (eval_app_congr x s h)

theorem eval_iter {M : Type} [Mul M] (x : M) (D : List (Bool × T)) (v : T)
    (h : eval x (plug D v) = eval x v) (k : ℕ) : eval x ((plug D)^[k] v) = eval x v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (eval_plug_congr x D ih).trans h

theorem leaves_iter (D : List (Bool × T)) (v : T) (k : ℕ) :
    leaves ((plug D)^[k] v) = leaves v + k * wl D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', leaves_plug, ih, Nat.succ_mul, Nat.add_assoc]

theorem path (t : T) : ∃ L : List (Bool × T), ∃ u : T, t = plug L u ∧ L.length = depth t := by
  induction t with
  | of a => exact ⟨[], FreeMagma.of a, rfl, rfl⟩
  | mul a b iha ihb =>
    obtain ⟨La, ua, ha, hla⟩ := iha
    obtain ⟨Lb, ub, hb, hlb⟩ := ihb
    rcases le_total (depth b) (depth a) with h | h
    · refine ⟨La ++ [(false, b)], ua, ?_, ?_⟩
      · rw [plug_append, ← ha]
        rfl
      · rw [List.length_append, hla]
        show depth a + 1 = max (depth a) (depth b) + 1
        rw [max_eq_left h]
    · refine ⟨Lb ++ [(true, a)], ub, ?_, ?_⟩
      · rw [plug_append, ← hb]
        rfl
      · rw [List.length_append, hlb]
        show depth b + 1 = max (depth a) (depth b) + 1
        rw [max_eq_right h]

theorem finite_depth (d : ℕ) : {t : T | depth t ≤ d}.Finite := by
  induction d with
  | zero =>
    refine (Set.finite_singleton (FreeMagma.of ())).subset fun t ht => ?_
    cases t with
    | of a => rfl
    | mul a b => exact absurd (show max (depth a) (depth b) + 1 ≤ 0 from ht) (Nat.not_succ_le_zero _)
  | succ d ih =>
    refine ((Set.finite_singleton (FreeMagma.of ())).union
      (Set.Finite.image2 (fun a b : T => a * b) ih ih)).subset fun t ht => ?_
    cases t with
    | of a => exact Or.inl rfl
    | mul a b =>
      have h : max (depth a) (depth b) ≤ d := Nat.le_of_succ_le_succ ht
      exact Or.inr ⟨a, (le_max_left _ _).trans h, b, (le_max_right _ _).trans h, rfl⟩

theorem eval_gen (c : ℕ) (t : T) :
    eval (Multiplicative.ofAdd (1 : ZMod (2 * c))) t
      = Multiplicative.ofAdd ((leaves t : ℕ) : ZMod (2 * c)) := by
  induction t with
  | of a =>
    show Multiplicative.ofAdd (1 : ZMod (2 * c)) = Multiplicative.ofAdd (((1 : ℕ) : ZMod (2 * c)))
    rw [Nat.cast_one]
  | mul a b iha ihb =>
    show eval (Multiplicative.ofAdd (1 : ZMod (2 * c))) (a * b)
      = Multiplicative.ofAdd (((leaves a + leaves b : ℕ) : ZMod (2 * c)))
    rw [eval_mul, iha, ihb, Nat.cast_add]
    rfl

end MO488758

open MO488758 in
theorem OMA.solution : type_of% @OMA.S_mo_488758.main := by
  classical
  intro M _ _ x m hT
  have _ : Fintype M := Fintype.ofFinite M
  -- a deep term
  obtain ⟨t, ht, hdepth⟩ : ∃ t : T, eval x t = m ∧ Fintype.card M ≤ depth t := by
    by_contra hcon
    refine hT ((finite_depth (Fintype.card M)).subset fun t ht => ?_)
    by_contra hd
    exact hcon ⟨t, ht, (not_le.mp hd).le⟩
  obtain ⟨L, u, rfl, hL⟩ := path t
  -- two prefixes with the same value
  obtain ⟨i, j, hlt, hjn, he⟩ : ∃ i j : ℕ, i < j ∧ j ≤ L.length ∧
      eval x (plug (L.take i) u) = eval x (plug (L.take j) u) := by
    obtain ⟨p, q, hpq, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (L.length + 1) => eval x (plug (L.take k) u))
      (by rw [Fintype.card_fin]; omega)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
    · exact ⟨p, q, h, Nat.le_of_lt_succ q.isLt, hf⟩
    · exact ⟨q, p, h, Nat.le_of_lt_succ p.isLt, hf.symm⟩
  -- the three pieces
  have hsplit : L.take j = L.take i ++ (L.drop i).take (j - i) := by
    have h1 : j = i + (j - i) := by omega
    conv_lhs => rw [h1]
    exact List.take_add
  have hD : (L.drop i).take (j - i) ≠ [] := by
    intro h
    have h2 := congrArg List.length h
    rw [List.length_take, List.length_drop, List.length_nil] at h2
    omega
  have hloop : eval x (plug ((L.drop i).take (j - i)) (plug (L.take i) u))
      = eval x (plug (L.take i) u) := by
    rw [← plug_append, ← hsplit]
    exact he.symm
  have hwhole : plug L u = plug (L.drop j) (plug ((L.drop i).take (j - i)) (plug (L.take i) u)) := by
    have h1 : plug L u = plug (L.drop j) (plug (L.take j) u) := by
      rw [← plug_append, List.take_append_drop]
    rw [h1, hsplit, plug_append]
  have hc : 0 < wl ((L.drop i).take (j - i)) := wl_pos _ hD
  -- abbreviations
  obtain ⟨D, hDdef⟩ : ∃ D : List (Bool × T), D = (L.drop i).take (j - i) := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : T, v = plug (L.take i) u := ⟨_, rfl⟩
  rw [← hDdef, ← hvdef] at hloop hwhole
  rw [← hDdef] at hc
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = wl D := ⟨_, rfl⟩
  rw [← hcdef] at hc
  have h_eval : ∀ k : ℕ, eval x (plug (L.drop j) ((plug D)^[k] v)) = m := by
    intro k
    rw [eval_plug_congr x (L.drop j) ((eval_iter x D v hloop k).trans hloop.symm), ← hwhole]
    exact ht
  have h_leaves : ∀ k : ℕ, leaves (plug (L.drop j) ((plug D)^[k] v))
      = leaves v + k * c + wl (L.drop j) := by
    intro k
    rw [leaves_plug, leaves_iter, hcdef]
  have hinj : ∀ a b : ℕ, a * c = b * c → a = b := fun a b h => Nat.eq_of_mul_eq_mul_right hc h
  have hne0 : NeZero (2 * c) := ⟨by omega⟩
  refine ⟨Multiplicative (ZMod (2 * c)), inferInstance, inferInstance,
    Multiplicative.ofAdd (1 : ZMod (2 * c)),
    Multiplicative.ofAdd (((leaves v + wl (L.drop j) : ℕ) : ZMod (2 * c))),
    Multiplicative.ofAdd (((leaves v + wl (L.drop j) + c : ℕ) : ZMod (2 * c))), ?_, ?_, ?_⟩
  · intro h
    have h1 := Multiplicative.ofAdd.injective h
    rw [ZMod.natCast_eq_natCast_iff] at h1
    have h2 := (Nat.modEq_iff_dvd' (Nat.le_add_right _ c)).mp h1
    rw [Nat.add_sub_cancel_left] at h2
    have h3 := Nat.le_of_dvd hc h2
    omega
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => plug (L.drop j) ((plug D)^[2 * k] v)) (fun a b hab => ?_) (fun k => ?_)
    · have h1 := congrArg leaves hab
      simp only [h_leaves] at h1
      have h2 := hinj _ _ (Nat.add_left_cancel (Nat.add_right_cancel h1))
      omega
    · refine ⟨h_eval _, ?_⟩
      rw [eval_gen, h_leaves]
      have e : leaves v + 2 * k * c + wl (L.drop j) = leaves v + wl (L.drop j) + 2 * c * k := by
        ring
      rw [e, Nat.cast_add (leaves v + wl (L.drop j)) (2 * c * k), Nat.cast_mul (2 * c) k,
        ZMod.natCast_self, zero_mul, add_zero]
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => plug (L.drop j) ((plug D)^[2 * k + 1] v)) (fun a b hab => ?_) (fun k => ?_)
    · have h1 := congrArg leaves hab
      simp only [h_leaves] at h1
      have h2 := hinj _ _ (Nat.add_left_cancel (Nat.add_right_cancel h1))
      omega
    · refine ⟨h_eval _, ?_⟩
      rw [eval_gen, h_leaves]
      have e : leaves v + (2 * k + 1) * c + wl (L.drop j)
          = leaves v + wl (L.drop j) + c + 2 * c * k := by ring
      rw [e, Nat.cast_add (leaves v + wl (L.drop j) + c) (2 * c * k), Nat.cast_mul (2 * c) k,
        ZMod.natCast_self, zero_mul, add_zero]
