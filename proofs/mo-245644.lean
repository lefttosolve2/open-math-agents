import OMAStatements.S_mo_245644
import Mathlib

namespace OMA.MO245644
open OMA.S_mo_245644

variable {U : Type} {mem : U → U → Prop}

theorem set_of_mem {x Y : U} (hx : mem x Y) : IsSet mem x := ⟨Y, hx⟩

theorem upair_unique (h : MendelsonFinite mem) {z z' x y : U} (hz : IsUPair mem z x y)
    (hz' : IsUPair mem z' x y) : z = z' :=
  h.ext _ _ (fun w => (hz w).trans (hz' w).symm)

theorem opair_unique (h : MendelsonFinite mem) {p q x y : U} (hp : IsOPair mem p x y)
    (hq : IsOPair mem q x y) : p = q := by
  obtain ⟨a, b, ha, hb, hp⟩ := hp
  obtain ⟨a', b', ha', hb', hq⟩ := hq
  have e1 := upair_unique h ha ha'
  have e2 := upair_unique h hb hb'
  subst e1
  subst e2
  exact upair_unique h hp hq

theorem opair_exists (h : MendelsonFinite mem) {x y : U} (hx : IsSet mem x) (hy : IsSet mem y) :
    ∃ p, IsSet mem p ∧ IsOPair mem p x y := by
  obtain ⟨a, ha, ha'⟩ := h.pairing x x hx hx
  obtain ⟨b, hb, hb'⟩ := h.pairing x y hx hy
  obtain ⟨p, hp, hp'⟩ := h.pairing a b ha hb
  exact ⟨p, hp, a, b, ha', hb', hp'⟩

open Classical in
/-- The Kuratowski pair as a function (junk outside sets). -/
noncomputable def kp (mem : U → U → Prop) (x y : U) : U :=
  if hh : ∃ p, IsSet mem p ∧ IsOPair mem p x y then hh.choose else x

theorem kp_spec (h : MendelsonFinite mem) {x y : U} (hx : IsSet mem x) (hy : IsSet mem y) :
    IsSet mem (kp mem x y) ∧ IsOPair mem (kp mem x y) x y := by
  have hh := opair_exists h hx hy
  rw [kp, dif_pos hh]
  exact hh.choose_spec

theorem kp_set (h : MendelsonFinite mem) {x y : U} (hx : IsSet mem x) (hy : IsSet mem y) :
    IsSet mem (kp mem x y) := (kp_spec h hx hy).1

theorem pairIn_iff (h : MendelsonFinite mem) {x y X : U} (hx : IsSet mem x) (hy : IsSet mem y) :
    PairIn mem x y X ↔ mem (kp mem x y) X := by
  constructor
  · rintro ⟨p, hp, hpX⟩
    rwa [opair_unique h (kp_spec h hx hy).2 hp]
  · intro hk
    exact ⟨_, (kp_spec h hx hy).2, hk⟩

theorem tripIn_iff (h : MendelsonFinite mem) {x y z X : U} (hx : IsSet mem x) (hy : IsSet mem y)
    (hz : IsSet mem z) : TripIn mem x y z X ↔ mem (kp mem (kp mem x y) z) X := by
  constructor
  · rintro ⟨p, hp, hpz⟩
    have : p = kp mem x y := opair_unique h hp (kp_spec h hx hy).2
    subst this
    exact (pairIn_iff h (kp_set h hx hy) hz).1 hpz
  · intro hk
    exact ⟨_, (kp_spec h hx hy).2, (pairIn_iff h (kp_set h hx hy) hz).2 hk⟩

/-! ### Basic class operations -/

theorem c_inter (h : MendelsonFinite mem) (X Y : U) :
    ∃ Z, ∀ u, mem u Z ↔ mem u X ∧ mem u Y := by
  obtain ⟨Z, hZ⟩ := h.B2 X Y
  refine ⟨Z, fun u => ?_⟩
  by_cases hu : IsSet mem u
  · exact hZ u hu
  · constructor
    · intro hm
      exact absurd ⟨Z, hm⟩ hu
    · intro hm
      exact absurd ⟨X, hm.1⟩ hu

theorem c_compl (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u, IsSet mem u → (mem u Z ↔ ¬ mem u X) := h.B3 X

theorem c_empty (h : MendelsonFinite mem) : ∃ Z, ∀ u, ¬ mem u Z := by
  obtain ⟨X, -⟩ := h.B1
  obtain ⟨Y, hY⟩ := c_compl h X
  obtain ⟨Z, hZ⟩ := c_inter h X Y
  refine ⟨Z, fun u hu => ?_⟩
  have h1 := (hZ u).1 hu
  exact ((hY u ⟨X, h1.1⟩).1 h1.2) h1.1

theorem c_univ (h : MendelsonFinite mem) : ∃ Z, ∀ u, IsSet mem u → mem u Z := by
  obtain ⟨E, hE⟩ := c_empty h
  obtain ⟨Z, hZ⟩ := c_compl h E
  exact ⟨Z, fun u hu => (hZ u hu).2 (hE u)⟩

theorem c_union (h : MendelsonFinite mem) (X Y : U) :
    ∃ Z, ∀ u, IsSet mem u → (mem u Z ↔ mem u X ∨ mem u Y) := by
  obtain ⟨X', hX'⟩ := c_compl h X
  obtain ⟨Y', hY'⟩ := c_compl h Y
  obtain ⟨W, hW⟩ := c_inter h X' Y'
  obtain ⟨Z, hZ⟩ := c_compl h W
  refine ⟨Z, fun u hu => ?_⟩
  rw [hZ u hu, hW u, hX' u hu, hY' u hu]
  tauto

theorem c_dom (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u, IsSet mem u → (mem u Z ↔ ∃ v, IsSet mem v ∧ mem (kp mem u v) X) := by
  obtain ⟨Z, hZ⟩ := h.B4 X
  refine ⟨Z, fun u hu => ?_⟩
  rw [hZ u hu]
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, (pairIn_iff h hu hv).1 hp⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, hv, (pairIn_iff h hu hv).2 hp⟩

theorem c_prodV (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v, IsSet mem u → IsSet mem v → (mem (kp mem u v) Z ↔ mem u X) := by
  obtain ⟨Z, hZ⟩ := h.B5 X
  exact ⟨Z, fun u v hu hv => (pairIn_iff h hu hv).symm.trans (hZ u v hu hv)⟩

theorem c_mem (h : MendelsonFinite mem) :
    ∃ E, ∀ u v, IsSet mem u → IsSet mem v → (mem (kp mem u v) E ↔ mem u v) := by
  obtain ⟨E, hE⟩ := h.B1
  exact ⟨E, fun u v hu hv => (pairIn_iff h hu hv).symm.trans (hE u v hu hv)⟩

theorem c_rot (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
      (mem (kp mem (kp mem u v) w) Z ↔ mem (kp mem (kp mem v w) u) X) := by
  obtain ⟨Z, hZ⟩ := h.B6 X
  exact ⟨Z, fun u v w hu hv hw =>
    (tripIn_iff h hu hv hw).symm.trans ((hZ u v w hu hv hw).trans (tripIn_iff h hv hw hu))⟩

theorem c_sw (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
      (mem (kp mem (kp mem u v) w) Z ↔ mem (kp mem (kp mem u w) v) X) := by
  obtain ⟨Z, hZ⟩ := h.B7 X
  exact ⟨Z, fun u v w hu hv hw =>
    (tripIn_iff h hu hv hw).symm.trans ((hZ u v w hu hv hw).trans (tripIn_iff h hu hw hv))⟩

/-! ### Derived operations -/

theorem c_pV (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
      (mem (kp mem (kp mem u v) w) Z ↔ mem (kp mem u v) X) := by
  obtain ⟨Z, hZ⟩ := c_prodV h X
  exact ⟨Z, fun u v w hu hv hw => hZ _ _ (kp_set h hu hv) hw⟩

theorem c_mid (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
      (mem (kp mem (kp mem u v) w) Z ↔ mem (kp mem u w) X) := by
  obtain ⟨Y, hY⟩ := c_pV h X
  obtain ⟨Z, hZ⟩ := c_sw h Y
  exact ⟨Z, fun u v w hu hv hw => (hZ u v w hu hv hw).trans (hY u w v hu hw hv)⟩

theorem c_L (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
      (mem (kp mem (kp mem u v) w) Z ↔ mem (kp mem v w) X) := by
  obtain ⟨Y, hY⟩ := c_pV h X
  obtain ⟨Z, hZ⟩ := c_rot h Y
  exact ⟨Z, fun u v w hu hv hw => (hZ u v w hu hv hw).trans (hY v w u hv hw hu)⟩

theorem c_conv (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v, IsSet mem u → IsSet mem v → (mem (kp mem u v) Z ↔ mem (kp mem v u) X) := by
  obtain ⟨Y, hY⟩ := c_mid h X
  obtain ⟨W, hW⟩ := c_rot h Y
  obtain ⟨Z, hZ⟩ := c_dom h W
  refine ⟨Z, fun u v hu hv => ?_⟩
  rw [hZ _ (kp_set h hu hv)]
  constructor
  · rintro ⟨w, hw, hm⟩
    rwa [hW u v w hu hv hw, hY v w u hv hw hu] at hm
  · intro hm
    refine ⟨u, hu, ?_⟩
    rwa [hW u v u hu hv hu, hY v u u hv hu hu]

theorem c_Vx (h : MendelsonFinite mem) (X : U) :
    ∃ Z, ∀ u v, IsSet mem u → IsSet mem v → (mem (kp mem u v) Z ↔ mem v X) := by
  obtain ⟨Y, hY⟩ := c_prodV h X
  obtain ⟨Z, hZ⟩ := c_conv h Y
  exact ⟨Z, fun u v hu hv => (hZ u v hu hv).trans (hY v u hv hu)⟩

theorem c_id (h : MendelsonFinite mem) :
    ∃ Z, ∀ u v, IsSet mem u → IsSet mem v → (mem (kp mem u v) Z ↔ u = v) := by
  obtain ⟨E, hE⟩ := c_mem h
  obtain ⟨E', hE'⟩ := c_conv h E
  obtain ⟨A, hA⟩ := c_mid h E'
  obtain ⟨B, hB⟩ := c_L h E'
  obtain ⟨A', hA'⟩ := c_compl h A
  obtain ⟨B', hB'⟩ := c_compl h B
  obtain ⟨D1, hD1⟩ := c_inter h A B'
  obtain ⟨D2, hD2⟩ := c_inter h B A'
  obtain ⟨D, hD⟩ := c_union h D1 D2
  obtain ⟨F, hF⟩ := c_dom h D
  obtain ⟨Z, hZ⟩ := c_compl h F
  have key : ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
      (mem (kp mem (kp mem u v) w) D ↔ ¬ (mem w u ↔ mem w v)) := by
    intro u v w hu hv hw
    have huv := kp_set h hu hv
    have ht := kp_set h huv hw
    rw [hD _ ht, hD1, hD2, hA' _ ht, hB' _ ht, hA u v w hu hv hw, hB u v w hu hv hw,
      hE' u w hu hw, hE' v w hv hw, hE w u hw hu, hE w v hw hv]
    tauto
  refine ⟨Z, fun u v hu hv => ?_⟩
  have huv := kp_set h hu hv
  rw [hZ _ huv, hF _ huv]
  constructor
  · intro hn
    apply h.ext
    intro z
    by_cases hz : IsSet mem z
    · by_contra hc
      exact hn ⟨z, hz, (key u v z hu hv hz).2 hc⟩
    · constructor
      · intro hm
        exact absurd ⟨u, hm⟩ hz
      · intro hm
        exact absurd ⟨v, hm⟩ hz
  · rintro rfl ⟨w, hw, hm⟩
    exact ((key u u w hu hu hw).1 hm) Iff.rfl

theorem c_const (h : MendelsonFinite mem) (a : U) (ha : IsSet mem a) :
    ∃ Z, ∀ u v, IsSet mem u → IsSet mem v → (mem (kp mem u v) Z ↔ v = a) := by
  obtain ⟨s, -, hs⟩ := h.pairing a a ha ha
  obtain ⟨Z, hZ⟩ := c_Vx h s
  refine ⟨Z, fun u v hu hv => ?_⟩
  rw [hZ u v hu hv, hs v]
  exact or_self_iff

/-! ### Tuples -/

/-- `tup e n ρ = (e, ρ (n-1), ..., ρ 0)`, nested to the left. -/
noncomputable def tup (mem : U → U → Prop) (e : U) : ℕ → (ℕ → U) → U
  | 0, _ => e
  | n + 1, ρ => kp mem (tup mem e n (fun i => ρ (i + 1))) (ρ 0)

theorem tup_set (h : MendelsonFinite mem) {e : U} (he : IsSet mem e) :
    ∀ (n : ℕ) (ρ : ℕ → U), (∀ i, IsSet mem (ρ i)) → IsSet mem (tup mem e n ρ)
  | 0, _, _ => he
  | n + 1, ρ, hρ => kp_set h (tup_set h he n _ (fun i => hρ (i + 1))) (hρ 0)

theorem tup_succ (e : U) (n : ℕ) (ρ : ℕ → U) :
    tup mem e (n + 1) ρ = kp mem (tup mem e n (fun i => ρ (i + 1))) (ρ 0) := rfl

theorem tup_scons (e y : U) (n : ℕ) (ρ : ℕ → U) :
    tup mem e (n + 1) (scons y ρ) = kp mem (tup mem e n ρ) y := rfl

/-- First `n` variables from `ρ`, the rest from `σ`. -/
def app (n : ℕ) (ρ σ : ℕ → U) : ℕ → U := fun i => if i < n then ρ i else σ (i - n)

theorem scons_app (y : U) (ρ σ : ℕ → U) (n : ℕ) :
    scons y (app n ρ σ) = app (n + 1) (scons y ρ) σ := by
  funext i
  cases i with
  | zero => simp [app, scons]
  | succ k =>
    simp only [app, scons]
    by_cases hk : k < n
    · simp [hk]
    · have hk' : ¬ k + 1 < n + 1 := by omega
      rw [if_neg hk, if_neg hk']
      congr 1
      omega

theorem app_zero (ρ σ : ℕ → U) : app 0 ρ σ = σ := by
  funext i
  simp [app]

theorem scons_set {y : U} {ρ : ℕ → U} (hy : IsSet mem y) (hρ : ∀ i, IsSet mem (ρ i)) :
    ∀ i, IsSet mem (scons y ρ i)
  | 0 => hy
  | i + 1 => hρ i

theorem app_set {n : ℕ} {ρ σ : ℕ → U} (hρ : ∀ i, IsSet mem (ρ i)) (hσ : ∀ i, IsSet mem (σ i)) :
    ∀ i, IsSet mem (app n ρ σ i) := by
  intro i
  unfold app
  split_ifs
  · exact hρ i
  · exact hσ _

theorem c_proj (h : MendelsonFinite mem) {e : U} (he : IsSet mem e) :
    ∀ n i, i < n → ∃ P, ∀ ρ : ℕ → U, (∀ j, IsSet mem (ρ j)) → ∀ a, IsSet mem a →
      (mem (kp mem (tup mem e n ρ) a) P ↔ a = ρ i) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      obtain ⟨I, hI⟩ := c_id h
      obtain ⟨P, hP⟩ := c_L h I
      refine ⟨P, fun ρ hρ a ha => ?_⟩
      rw [tup_succ, hP _ _ _ (tup_set h he n _ (fun j => hρ (j + 1))) (hρ 0) ha,
        hI _ _ (hρ 0) ha]
      exact eq_comm
    | succ k =>
      obtain ⟨P', hP'⟩ := ih k (by omega)
      obtain ⟨P, hP⟩ := c_mid h P'
      refine ⟨P, fun ρ hρ a ha => ?_⟩
      have ht := tup_set h he n _ (fun j => hρ (j + 1))
      rw [tup_succ, hP _ _ _ ht (hρ 0) ha, hP' _ (fun j => hρ (j + 1)) a ha]

theorem c_term (h : MendelsonFinite mem) {e : U} (he : IsSet mem e) (c σ : ℕ → U)
    (hσ : ∀ i, IsSet mem (σ i)) (n : ℕ) (τ : Tm) :
    ∃ R, ∀ ρ : ℕ → U, (∀ j, IsSet mem (ρ j)) → ∀ a, IsSet mem a →
      (mem (kp mem (tup mem e n ρ) a) R ↔ a = τ.val (app n ρ σ) c) := by
  cases τ with
  | var i =>
    by_cases hi : i < n
    · obtain ⟨P, hP⟩ := c_proj h he n i hi
      refine ⟨P, fun ρ hρ a ha => ?_⟩
      rw [hP ρ hρ a ha]
      simp [Tm.val, app, hi]
    · obtain ⟨K, hK⟩ := c_const h (σ (i - n)) (hσ _)
      refine ⟨K, fun ρ hρ a ha => ?_⟩
      rw [hK _ _ (tup_set h he n ρ hρ) ha]
      simp [Tm.val, app, hi]
  | cls k =>
    by_cases hk : IsSet mem (c k)
    · obtain ⟨K, hK⟩ := c_const h (c k) hk
      refine ⟨K, fun ρ hρ a ha => ?_⟩
      rw [hK _ _ (tup_set h he n ρ hρ) ha]
      simp [Tm.val]
    · obtain ⟨K, hK⟩ := c_empty h
      refine ⟨K, fun ρ hρ a ha => ?_⟩
      simp only [Tm.val]
      constructor
      · intro hm
        exact absurd hm (hK _)
      · rintro rfl
        exact absurd ha hk

theorem c_atom2 (h : MendelsonFinite mem) {e : U} (he : IsSet mem e) (c σ : ℕ → U)
    (hσ : ∀ i, IsSet mem (σ i)) (n : ℕ) (τ1 τ2 : Tm) (X : U) (q : U → U → Prop)
    (hX : ∀ a b, IsSet mem a → IsSet mem b → (mem (kp mem a b) X ↔ q a b)) :
    ∃ Z, ∀ ρ : ℕ → U, (∀ j, IsSet mem (ρ j)) →
      (mem (tup mem e n ρ) Z ↔ ∃ a b, IsSet mem a ∧ IsSet mem b ∧
        a = τ1.val (app n ρ σ) c ∧ b = τ2.val (app n ρ σ) c ∧ q a b) := by
  obtain ⟨R1, hR1⟩ := c_term h he c σ hσ n τ1
  obtain ⟨R2, hR2⟩ := c_term h he c σ hσ n τ2
  obtain ⟨W1, hW1⟩ := c_pV h R1
  obtain ⟨W2, hW2⟩ := c_mid h R2
  obtain ⟨W3, hW3⟩ := c_L h X
  obtain ⟨W12, hW12⟩ := c_inter h W1 W2
  obtain ⟨W, hW⟩ := c_inter h W12 W3
  obtain ⟨D, hD⟩ := c_dom h W
  obtain ⟨Z, hZ⟩ := c_dom h D
  refine ⟨Z, fun ρ hρ => ?_⟩
  have ht := tup_set h he n ρ hρ
  rw [hZ _ ht]
  constructor
  · rintro ⟨a, ha, hm⟩
    rw [hD _ (kp_set h ht ha)] at hm
    obtain ⟨b, hb, hm⟩ := hm
    rw [hW, hW12, hW1 _ _ _ ht ha hb, hW2 _ _ _ ht ha hb, hW3 _ _ _ ht ha hb,
      hR1 ρ hρ a ha, hR2 ρ hρ b hb, hX a b ha hb] at hm
    exact ⟨a, b, ha, hb, hm.1.1, hm.1.2, hm.2⟩
  · rintro ⟨a, b, ha, hb, h1, h2, h3⟩
    refine ⟨a, ha, ?_⟩
    rw [hD _ (kp_set h ht ha)]
    refine ⟨b, hb, ?_⟩
    rw [hW, hW12, hW1 _ _ _ ht ha hb, hW2 _ _ _ ht ha hb, hW3 _ _ _ ht ha hb,
      hR1 ρ hρ a ha, hR2 ρ hρ b hb, hX a b ha hb]
    exact ⟨⟨h1, h2⟩, h3⟩

theorem c_constProp (h : MendelsonFinite mem) (P : Prop) (e : U) (n : ℕ) :
    ∃ Z, ∀ ρ : ℕ → U, IsSet mem (tup mem e n ρ) → (mem (tup mem e n ρ) Z ↔ P) := by
  by_cases hP : P
  · obtain ⟨Z, hZ⟩ := c_univ h
    exact ⟨Z, fun ρ ht => iff_of_true (hZ _ ht) hP⟩
  · obtain ⟨Z, hZ⟩ := c_empty h
    exact ⟨Z, fun ρ _ => iff_of_false (hZ _) hP⟩

theorem c_main (h : MendelsonFinite mem) {e : U} (he : IsSet mem e) (c : ℕ → U) :
    ∀ (φ : Fml) (n : ℕ) (σ : ℕ → U), (∀ i, IsSet mem (σ i)) →
      ∃ Z, ∀ ρ : ℕ → U, (∀ j, IsSet mem (ρ j)) →
        (mem (tup mem e n ρ) Z ↔ φ.eval mem c (app n ρ σ)) := by
  intro φ
  induction φ with
  | mem τ1 τ2 =>
    intro n σ hσ
    cases τ2 with
    | var j =>
      obtain ⟨E, hE⟩ := c_mem h
      obtain ⟨Z, hZ⟩ := c_atom2 h he c σ hσ n τ1 (Tm.var j) E (fun a b => mem a b) hE
      refine ⟨Z, fun ρ hρ => ?_⟩
      rw [hZ ρ hρ]
      simp only [Fml.eval]
      constructor
      · rintro ⟨a, b, -, -, rfl, rfl, hab⟩
        exact hab
      · intro hm
        exact ⟨_, _, ⟨_, hm⟩, app_set hρ hσ j, rfl, rfl, hm⟩
    | cls k =>
      obtain ⟨R1, hR1⟩ := c_term h he c σ hσ n τ1
      obtain ⟨V, hV⟩ := c_Vx h (c k)
      obtain ⟨W, hW⟩ := c_inter h R1 V
      obtain ⟨Z, hZ⟩ := c_dom h W
      refine ⟨Z, fun ρ hρ => ?_⟩
      have ht := tup_set h he n ρ hρ
      rw [hZ _ ht]
      simp only [Fml.eval, Tm.val]
      constructor
      · rintro ⟨a, ha, hm⟩
        rw [hW, hR1 ρ hρ a ha, hV _ _ ht ha] at hm
        obtain ⟨rfl, hm⟩ := hm
        exact hm
      · intro hm
        refine ⟨_, ⟨_, hm⟩, ?_⟩
        rw [hW, hR1 ρ hρ _ ⟨_, hm⟩, hV _ _ ht ⟨_, hm⟩]
        exact ⟨rfl, hm⟩
  | eq τ1 τ2 =>
    intro n σ hσ
    obtain ⟨I, hI⟩ := c_id h
    obtain ⟨Z, hZ⟩ := c_atom2 h he c σ hσ n τ1 τ2 I (fun a b => a = b) hI
    have hgen : ∀ ρ : ℕ → U, (∀ j, IsSet mem (ρ j)) →
        (IsSet mem (τ1.val (app n ρ σ) c) ∨ IsSet mem (τ2.val (app n ρ σ) c)) →
        (mem (tup mem e n ρ) Z ↔ Fml.eval mem c (app n ρ σ) (Fml.eq τ1 τ2)) := by
      intro ρ hρ hs
      rw [hZ ρ hρ]
      simp only [Fml.eval]
      constructor
      · rintro ⟨a, b, -, -, rfl, rfl, hab⟩
        exact hab
      · intro hm
        rw [hm] at hs ⊢
        have hs' : IsSet mem (τ2.val (app n ρ σ) c) := hs.elim id id
        exact ⟨_, _, hs', hs', rfl, rfl, rfl⟩
    cases τ1 with
    | var i =>
      exact ⟨Z, fun ρ hρ => hgen ρ hρ (Or.inl (app_set hρ hσ i))⟩
    | cls k =>
      cases τ2 with
      | var j =>
        exact ⟨Z, fun ρ hρ => hgen ρ hρ (Or.inr (app_set hρ hσ j))⟩
      | cls l =>
        obtain ⟨Z', hZ'⟩ := c_constProp h (c k = c l) e n
        exact ⟨Z', fun ρ hρ => hZ' ρ (tup_set h he n ρ hρ)⟩
  | neg φ ih =>
    intro n σ hσ
    obtain ⟨Z1, hZ1⟩ := ih n σ hσ
    obtain ⟨Z, hZ⟩ := c_compl h Z1
    refine ⟨Z, fun ρ hρ => ?_⟩
    rw [hZ _ (tup_set h he n ρ hρ), hZ1 ρ hρ]
    rfl
  | and φ ψ ih1 ih2 =>
    intro n σ hσ
    obtain ⟨Z1, hZ1⟩ := ih1 n σ hσ
    obtain ⟨Z2, hZ2⟩ := ih2 n σ hσ
    obtain ⟨Z, hZ⟩ := c_inter h Z1 Z2
    refine ⟨Z, fun ρ hρ => ?_⟩
    rw [hZ, hZ1 ρ hρ, hZ2 ρ hρ]
    rfl
  | or φ ψ ih1 ih2 =>
    intro n σ hσ
    obtain ⟨Z1, hZ1⟩ := ih1 n σ hσ
    obtain ⟨Z2, hZ2⟩ := ih2 n σ hσ
    obtain ⟨Z, hZ⟩ := c_union h Z1 Z2
    refine ⟨Z, fun ρ hρ => ?_⟩
    rw [hZ _ (tup_set h he n ρ hρ), hZ1 ρ hρ, hZ2 ρ hρ]
    rfl
  | imp φ ψ ih1 ih2 =>
    intro n σ hσ
    obtain ⟨Z1, hZ1⟩ := ih1 n σ hσ
    obtain ⟨Z2, hZ2⟩ := ih2 n σ hσ
    obtain ⟨Z1', hZ1'⟩ := c_compl h Z1
    obtain ⟨Z, hZ⟩ := c_union h Z1' Z2
    refine ⟨Z, fun ρ hρ => ?_⟩
    have ht := tup_set h he n ρ hρ
    rw [hZ _ ht, hZ1' _ ht, hZ1 ρ hρ, hZ2 ρ hρ]
    simp only [Fml.eval]
    tauto
  | ex φ ih =>
    intro n σ hσ
    obtain ⟨Z1, hZ1⟩ := ih (n + 1) σ hσ
    obtain ⟨Z, hZ⟩ := c_dom h Z1
    refine ⟨Z, fun ρ hρ => ?_⟩
    rw [hZ _ (tup_set h he n ρ hρ)]
    simp only [Fml.eval]
    constructor
    · rintro ⟨v, hv, hm⟩
      rw [← tup_scons, hZ1 _ (scons_set hv hρ), ← scons_app] at hm
      exact ⟨v, hv, hm⟩
    · rintro ⟨v, hv, hm⟩
      refine ⟨v, hv, ?_⟩
      rw [← tup_scons, hZ1 _ (scons_set hv hρ), ← scons_app]
      exact hm
  | all φ ih =>
    intro n σ hσ
    obtain ⟨Z1, hZ1⟩ := ih (n + 1) σ hσ
    obtain ⟨Z2, hZ2⟩ := c_compl h Z1
    obtain ⟨Z3, hZ3⟩ := c_dom h Z2
    obtain ⟨Z, hZ⟩ := c_compl h Z3
    refine ⟨Z, fun ρ hρ => ?_⟩
    have ht := tup_set h he n ρ hρ
    rw [hZ _ ht, hZ3 _ ht]
    simp only [Fml.eval]
    constructor
    · intro hn v hv
      by_contra hc
      apply hn
      refine ⟨v, hv, ?_⟩
      rw [hZ2 _ (kp_set h ht hv), ← tup_scons, hZ1 _ (scons_set hv hρ), ← scons_app]
      exact hc
    · rintro hall ⟨v, hv, hm⟩
      rw [hZ2 _ (kp_set h ht hv), ← tup_scons, hZ1 _ (scons_set hv hρ), ← scons_app] at hm
      exact hm (hall v hv)

end OMA.MO245644

theorem OMA.solution : type_of% @OMA.S_mo_245644.main := by
  intro U mem h φ c ρ hρ
  obtain ⟨Z, hZ⟩ := OMA.MO245644.c_main h (hρ 0) c φ 1 ρ hρ
  obtain ⟨K, hK⟩ := OMA.MO245644.c_const h (ρ 0) (hρ 0)
  obtain ⟨C, hC⟩ := OMA.MO245644.c_conv h Z
  obtain ⟨W, hW⟩ := OMA.MO245644.c_inter h C K
  obtain ⟨A, hA⟩ := OMA.MO245644.c_dom h W
  refine ⟨A, fun x hx => ?_⟩
  rw [hA x hx]
  have key := hZ (OMA.S_mo_245644.scons x ρ) (OMA.MO245644.scons_set hx hρ)
  rw [OMA.MO245644.tup_scons, ← OMA.MO245644.scons_app, OMA.MO245644.app_zero] at key
  constructor
  · rintro ⟨v, hv, hm⟩
    rw [hW, hC x v hx hv, hK x v hx hv] at hm
    obtain ⟨hm, rfl⟩ := hm
    exact key.1 hm
  · intro he
    refine ⟨ρ 0, hρ 0, ?_⟩
    rw [hW, hC x _ hx (hρ 0), hK x _ hx (hρ 0)]
    exact ⟨key.2 he, rfl⟩
