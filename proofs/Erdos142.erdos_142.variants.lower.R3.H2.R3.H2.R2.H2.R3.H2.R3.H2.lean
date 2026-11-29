import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3
import Mathlib

namespace OMA.S39C

/-- A 3-colouring of `ZMod 12`-residues without monochromatic 3-term progressions of nonzero step. -/
def V : Fin 12 → Fin 3 := ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]

theorem V_base : ∀ x y : Fin 12, V x = V (x + y) → V (x + y) = V (x + y + y) → y = 0 := by
  decide

def c1 (a : ℕ) : Fin 3 := V ⟨a % 12, Nat.mod_lt _ (by norm_num)⟩

theorem c1_step (a t : ℕ) (h1 : c1 a = c1 (a + t)) (h2 : c1 (a + t) = c1 (a + 2 * t)) : 12 ∣ t := by
  set x : Fin 12 := ⟨a % 12, Nat.mod_lt _ (by norm_num)⟩
  set y : Fin 12 := ⟨t % 12, Nat.mod_lt _ (by norm_num)⟩
  have e1 : (⟨(a + t) % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = x + y := by
    ext
    simp [x, y, Fin.val_add, Nat.add_mod]
  have e2 : (⟨(a + 2 * t) % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12) = x + y + y := by
    ext
    simp only [x, y, Fin.val_add]
    omega
  have h1' : V x = V (x + y) := by
    have := h1
    unfold c1 at this
    rw [e1] at this
    exact this
  have h2' : V (x + y) = V (x + y + y) := by
    have := h2
    unfold c1 at this
    rw [e1, e2] at this
    exact this
  have hy := V_base x y h1' h2'
  have : t % 12 = 0 := by
    have := congrArg Fin.val hy
    simpa [y] using this
  omega

def col : (k : ℕ) → ℕ → Fin (3 ^ k)
  | 0 => fun _ => 0
  | k + 1 => fun a => Fin.cast (pow_succ 3 k).symm (finProdFinEquiv (col k (a / 12), c1 a))

theorem col_succ_eq {k a b : ℕ} (h : col (k + 1) a = col (k + 1) b) :
    col k (a / 12) = col k (b / 12) ∧ c1 a = c1 b := by
  simp only [col] at h
  have h' := Fin.cast_injective _ h
  have h'' := finProdFinEquiv.injective h'
  simp only [Prod.mk.injEq] at h''
  exact h''

theorem col_step : ∀ (k a t : ℕ), col k a = col k (a + t) → col k (a + t) = col k (a + 2 * t) →
    12 ^ k ∣ t := by
  intro k
  induction k with
  | zero => intro a t _ _; simp
  | succ k ih =>
    intro a t h1 h2
    obtain ⟨g1, f1⟩ := col_succ_eq h1
    obtain ⟨g2, f2⟩ := col_succ_eq h2
    obtain ⟨s, rfl⟩ := c1_step a t f1 f2
    have q1 : (a + 12 * s) / 12 = a / 12 + s := by omega
    have q2 : (a + 2 * (12 * s)) / 12 = a / 12 + 2 * s := by omega
    rw [q1] at g1 g2
    rw [q2] at g2
    obtain ⟨u, hu⟩ := ih (a / 12) s g1 g2
    exact ⟨u, by rw [hu, pow_succ]; ring⟩

theorem coloring : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) →
    c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t :=
  fun k => ⟨col k, col_step k⟩

end OMA.S39C

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R3.H2 := OMA.S39C.coloring
