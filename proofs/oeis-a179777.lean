import OMAStatements.S_oeis_a179777
import Mathlib

/-!
OEIS A179777: A179776(k) = 1 for every k >= 164.

Proof outline. Binary trees are coded by A014486 codes (val). The stack machines tbA057163 and
tbA082356 compute the reflection (mirror) and the preorder child-flag parse (phi) on codes, so
a122245 (n + 2) = val (node (Vs n) leaf) with Vs (n + 1) = mirror (phi (Vs n)). For every
nonempty X and nonempty Y the tree F0 X Y returns to the same shape F0 X' Y' after four steps,
with both holes growing by 2. A kernel computation shows Vs 659 = F0 X Y with size Y = size X + 1,
so this holds for all Vs (659 + 4 j); one step later the center bit is forced to be 1. The two
remaining cases k = 164, 165 are kernel computations.
-/

namespace OMA.A179777Proof

open OMA.S_oeis_a179777

inductive Tr where
  | leaf : Tr
  | node : Tr → Tr → Tr
deriving DecidableEq

namespace Tr

def size : Tr → ℕ
  | leaf => 0
  | node l r => size l + size r + 1

def nz : Tr → ℕ
  | leaf => 0
  | node _ _ => 1

/-- A014486 code value: code(leaf) = empty, code(node l r) = 1 code(l) 0 code(r), MSB first. -/
def val : Tr → ℕ
  | leaf => 0
  | node l r => 2 ^ (2 * size l + 2 * size r + 1) + val l * 2 ^ (2 * size r + 1) + val r

/-- Value of the preorder child-flag word: each node contributes the two bits
(has left child, has right child), nodes in preorder, MSB first; length 2 * size. -/
def valF : Tr → ℕ
  | leaf => 0
  | node l r =>
    (2 * nz l + nz r) * 2 ^ (2 * (size l + size r)) + valF l * 2 ^ (2 * size r) + valF r

def mirror : Tr → Tr
  | leaf => leaf
  | node l r => node (mirror r) (mirror l)

mutual
def W : Tr → Tr → Tr
  | leaf, k => k
  | node leaf b, k => node (W b k) leaf
  | node (node a1 a2) b, k => node (W a1 (K a2)) (W b k)
def K : Tr → Tr
  | leaf => node leaf leaf
  | node a b => node leaf (W a (K b))
end

def psi : Tr → Tr
  | leaf => node leaf leaf
  | node l r => W l (K r)

def phi : Tr → Tr
  | leaf => node leaf leaf
  | node leaf q => node (phi q) leaf
  | node (node a b) q => node (psi (node a b)) (phi q)

def step (t : Tr) : Tr := mirror (phi t)

def V1 : Tr := node (node leaf (node leaf leaf)) leaf

def Vs : ℕ → Tr
  | 0 => V1
  | n + 1 => step (Vs n)

-- Machine step lemmas

theorem aux_even {m : ℕ} (hm : 0 < m) (st : List (ℕ × ℕ)) :
    tbA057163Aux (2 * m) st = tbA057163Aux m ((0, 1) :: st) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [h, tbA057163Aux.eq_def]
  have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [h1, h2, if_true]

theorem aux_odd (m lt ls rt rs : ℕ) (st : List (ℕ × ℕ)) :
    tbA057163Aux (2 * m + 1) ((lt, ls) :: (rt, rs) :: st) =
      tbA057163Aux m ((2 ^ (ls + rs) + rt * 2 ^ ls + lt, 1 + ls + rs) :: st) := by
  rw [tbA057163Aux.eq_def]
  have h1 : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [h1, h2, if_false]

theorem z0 {m : ℕ} (hm : 0 < m) (st : List (ℕ × ℕ)) :
    tbA082356Aux (4 * m) st = tbA082356Aux m ((4, 3) :: st) := by
  rw [tbA082356Aux.eq_def]
  have h1 : ¬ (4 * m ≤ 2) := by omega
  have h2 : 4 * m % 4 = 0 := by omega
  have h3 : 4 * m / 4 = m := by omega
  simp only [h1, h2, h3, if_false]

theorem z1 {m : ℕ} (hm : 0 < m) (rt rs : ℕ) (st : List (ℕ × ℕ)) :
    tbA082356Aux (4 * m + 1) ((rt, rs) :: st) =
      tbA082356Aux m ((2 ^ (1 + rs) + rt, 2 + rs) :: st) := by
  rw [tbA082356Aux]
  have h1 : ¬ (4 * m + 1 ≤ 2) := by omega
  have h2 : (4 * m + 1) % 4 = 1 := by omega
  have h3 : (4 * m + 1) / 4 = m := by omega
  simp only [h1, h2, h3, if_false]

theorem z2 {m : ℕ} (hm : 0 < m) (lt ls : ℕ) (st : List (ℕ × ℕ)) :
    tbA082356Aux (4 * m + 2) ((lt, ls) :: st) =
      tbA082356Aux m ((2 ^ (ls + 1) + lt * 2, ls + 2) :: st) := by
  rw [tbA082356Aux]
  have h1 : ¬ (4 * m + 2 ≤ 2) := by omega
  have h2 : (4 * m + 2) % 4 = 2 := by omega
  have h3 : (4 * m + 2) / 4 = m := by omega
  simp only [h1, h2, h3, if_false]

theorem z3 {m : ℕ} (hm : 0 < m) (lt ls rt rs : ℕ) (st : List (ℕ × ℕ)) :
    tbA082356Aux (4 * m + 3) ((lt, ls) :: (rt, rs) :: st) =
      tbA082356Aux m ((2 ^ (ls + rs) + lt * 2 ^ rs + rt, 1 + ls + rs) :: st) := by
  rw [tbA082356Aux]
  have h1 : ¬ (4 * m + 3 ≤ 2) := by omega
  have h2 : (4 * m + 3) % 4 = 3 := by omega
  have h3 : (4 * m + 3) / 4 = m := by omega
  simp only [h1, h2, h3, if_false]

theorem zstop {a : ℕ} (ha : a ≤ 2) (t s : ℕ) (st : List (ℕ × ℕ)) :
    tbA082356Aux a ((t, s) :: st) = t / 2 := by
  rw [tbA082356Aux]
  simp only [ha, if_true]

-- Tree facts

theorem m_size_mirror (t : Tr) : size (mirror t) = size t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp only [mirror, size, ihl, ihr]; omega

theorem m_val_lt (t : Tr) : val t < 2 ^ (2 * size t) := by
  induction t with
  | leaf => simp [val, size]
  | node l r ihl ihr =>
    simp only [val, size]
    have e1 : 2 ^ (2 * size l + 2 * size r + 1) = 2 ^ (2 * size l) * 2 ^ (2 * size r) * 2 := by
      ring
    have e2 : 2 ^ (2 * size r + 1) = 2 ^ (2 * size r) * 2 := by ring
    have e3 : 2 ^ (2 * (size l + size r + 1)) = 2 ^ (2 * size l) * 2 ^ (2 * size r) * 4 := by
      ring
    rw [e1, e2, e3]
    have hm := Nat.mul_le_mul_right (2 ^ (2 * size r)) (ihl : val l + 1 ≤ 2 ^ (2 * size l))
    nlinarith

theorem val_ge (t : Tr) (ht : t ≠ leaf) : 2 ^ (2 * size t - 1) ≤ val t := by
  cases t with
  | leaf => exact absurd rfl ht
  | node l r =>
    simp only [val, size]
    have : 2 * (size l + size r + 1) - 1 = 2 * size l + 2 * size r + 1 := by omega
    rw [this]
    omega

-- Mirror machine

theorem mirror_key (t : Tr) : ∀ (m : ℕ) (st : List (ℕ × ℕ)), (0 < m ∨ t ≠ leaf) →
    tbA057163Aux (m * 2 ^ (2 * size t + 1) + 2 * val t) st =
      tbA057163Aux m ((2 * val (mirror t), 2 * size t + 1) :: st) := by
  induction t with
  | leaf =>
    intro m st h
    have hm : 0 < m := by
      rcases h with h | h
      · exact h
      · exact absurd rfl h
    simp only [size, val, mirror]
    rw [show m * 2 ^ (2 * 0 + 1) + 2 * 0 = 2 * m by ring, aux_even hm]
  | node l r ihl ihr =>
    intro m st _
    have hin : m * 2 ^ (2 * size (node l r) + 1) + 2 * val (node l r) =
        ((2 * m + 1) * 2 ^ (2 * size l + 1) + 2 * val l) * 2 ^ (2 * size r + 1) + 2 * val r := by
      simp only [size, val]; ring
    have hpos : 0 < (2 * m + 1) * 2 ^ (2 * size l + 1) + 2 * val l := by positivity
    rw [hin, ihr _ st (Or.inl hpos), ihl _ _ (Or.inl (by omega)), aux_odd]
    simp only [mirror, val, size, m_size_mirror]
    congr 3 <;> ring

theorem tbA057163_val (t : Tr) (ht : t ≠ Tr.leaf) : tbA057163 (val t) = val (mirror t) := by
  have h2 : 0 < 2 ^ (2 * size t - 1) := by positivity
  have hpos : 0 < val t := lt_of_lt_of_le h2 (val_ge t ht)
  unfold tbA057163
  rw [← aux_even hpos]
  have := mirror_key t 0 [] (Or.inr ht)
  simp only [zero_mul, zero_add] at this
  rw [this, tbA057163Aux.eq_1]
  omega

-- Zigzag machine

theorem m_nz_leaf : nz leaf = 0 := rfl

theorem m_nz_of_ne (t : Tr) (ht : t ≠ leaf) : nz t = 1 := by
  cases t with
  | leaf => exact absurd rfl ht
  | node _ _ => rfl

theorem zig_key (u : Tr) : ∀ (m : ℕ) (st : List (ℕ × ℕ)), u ≠ leaf → 0 < m →
    tbA082356Aux (m * 2 ^ (2 * size u) + valF u) st =
      tbA082356Aux m ((2 * val u, 2 * size u + 1) :: st) := by
  induction u with
  | leaf => intro m st h; exact absurd rfl h
  | node l r ihl ihr =>
    intro m st _ hm
    by_cases hl : l = leaf
    · subst hl
      by_cases hr : r = leaf
      · subst hr
        have hin : m * 2 ^ (2 * size (node leaf leaf)) + valF (node leaf leaf) = 4 * m := by
          simp only [size, valF, nz]; ring
        rw [hin, z0 hm]
        simp [val, size]
      · have hnr := m_nz_of_ne r hr
        have hin : m * 2 ^ (2 * size (node leaf r)) + valF (node leaf r) =
            (4 * m + 1) * 2 ^ (2 * size r) + valF r := by
          simp only [size, valF, m_nz_leaf, hnr]; ring
        rw [hin, ihr _ st hr (by omega), z1 hm]
        simp only [val, size]
        congr 3 <;> ring
    · have hnl := m_nz_of_ne l hl
      by_cases hr : r = leaf
      · subst hr
        have hin : m * 2 ^ (2 * size (node l leaf)) + valF (node l leaf) =
            (4 * m + 2) * 2 ^ (2 * size l) + valF l := by
          simp only [size, valF, m_nz_leaf, hnl]; ring
        rw [hin, ihl _ st hl (by omega), z2 hm]
        simp only [val, size]
        congr 3
        ring
      · have hnr := m_nz_of_ne r hr
        have hin : m * 2 ^ (2 * size (node l r)) + valF (node l r) =
            ((4 * m + 3) * 2 ^ (2 * size l) + valF l) * 2 ^ (2 * size r) + valF r := by
          simp only [size, valF, hnl, hnr]; ring
        have hpos : 0 < (4 * m + 3) * 2 ^ (2 * size l) + valF l := by positivity
        rw [hin, ihr _ st hr hpos, ihl _ _ hl (by omega), z3 hm]
        simp only [val, size]
        congr 3 <;> ring

theorem tbA082356_val (V u : Tr) (hu : u ≠ Tr.leaf) (hs : size u = size V + 1)
    (hv : valF u = 4 * val V) : tbA082356 (val (Tr.node V Tr.leaf)) = val u := by
  have hval : val (node V leaf) = 2 * (2 ^ (2 * size V) + val V) := by
    simp only [val, size]; ring
  have hp : 0 < 2 ^ (2 * size V) := by positivity
  have hx : 0 < 2 ^ (2 * size V) + val V := by omega
  unfold tbA082356
  rw [hval, if_neg (by omega),
    show 2 * (2 ^ (2 * size V) + val V) / 2 = 2 ^ (2 * size V) + val V by omega]
  rw [← z0 hx]
  have h4 : 4 * (2 ^ (2 * size V) + val V) = 1 * 2 ^ (2 * size u) + valF u := by
    rw [hs, hv]; ring
  rw [h4, zig_key u 1 [] hu (by norm_num), zstop (by norm_num)]
  omega

-- a079946

theorem digits_len_val (t : Tr) (ht : t ≠ leaf) :
    (Nat.digits 2 (val t)).length = 2 * size t := by
  have hlo := val_ge t ht
  have hhi := m_val_lt t
  have hs : 1 ≤ size t := by
    cases t with
    | leaf => exact absurd rfl ht
    | node l r => simp [size]
  have h2 : 0 < 2 ^ (2 * size t - 1) := by positivity
  have hne : val t ≠ 0 := by omega
  rw [Nat.length_digits 2 (val t) (by norm_num) hne]
  have hhi' : val t < 2 ^ (2 * size t - 1 + 1) := by
    rwa [show 2 * size t - 1 + 1 = 2 * size t by omega]
  rw [Nat.log_eq_of_pow_le_of_lt_pow hlo hhi']
  omega

theorem a079946_val (t : Tr) (ht : t ≠ Tr.leaf) : a079946 (val t) = val (Tr.node t Tr.leaf) := by
  unfold a079946
  rw [digits_len_val t ht]
  simp only [val, size]
  ring

-- The value at 44

theorem tbA082356_44 : tbA082356 44 = 44 := by
  have e1 : tbA082356Aux 1 [(88, 7)] = 44 := by rw [zstop (by norm_num)]
  have e2 : tbA082356Aux 5 [(24, 5)] = 44 := by
    have h := z1 (m := 1) (by norm_num) 24 5 []
    norm_num at h
    rw [h, e1]
  have e3 : tbA082356Aux 22 [(4, 3)] = 44 := by
    have h := z2 (m := 5) (by norm_num) 4 3 []
    norm_num at h
    rw [h, e2]
  unfold tbA082356
  rw [if_neg (by norm_num)]
  exact e3

theorem tbA082358_44 : tbA082358 44 = val V1 := by
  unfold tbA082358
  rw [tbA082356_44]
  have h : (44 : ℕ) = val (node leaf (node (node leaf leaf) leaf)) := by decide
  rw [h, tbA057163_val _ (by decide)]
  rfl



-- Basic tree facts

theorem nz_node (l r : Tr) : nz (node l r) = 1 := rfl
theorem nz_leaf : nz leaf = 0 := rfl
theorem psi_node (l r : Tr) : psi (node l r) = W l (K r) := rfl

theorem nz_of_ne {t : Tr} (h : t ≠ leaf) : nz t = 1 := by
  cases t with
  | leaf => exact absurd rfl h
  | node l r => rfl

theorem size_mirror : ∀ t : Tr, size (mirror t) = size t
  | leaf => rfl
  | node l r => by simp only [mirror, size, size_mirror l, size_mirror r]; omega

theorem mirror_ne {t : Tr} (h : t ≠ leaf) : mirror t ≠ leaf := by
  cases t with
  | leaf => exact absurd rfl h
  | node l r => simp [mirror]

theorem K_ne (r : Tr) : K r ≠ leaf := by
  cases r <;> simp [K]

theorem W_ne (l k : Tr) (hk : k ≠ leaf) : W l k ≠ leaf := by
  cases l with
  | leaf => simpa [W] using hk
  | node a b => cases a <;> simp [W]

theorem psi_ne (t : Tr) : psi t ≠ leaf := by
  cases t with
  | leaf => simp [psi]
  | node l r => exact W_ne l (K r) (K_ne r)

theorem phi_ne (t : Tr) : phi t ≠ leaf := by
  rcases t with _ | ⟨_ | ⟨a, b⟩, q⟩ <;> simp [phi]

theorem nz_psi (t : Tr) : nz (psi t) = 1 := nz_of_ne (psi_ne t)
theorem nz_phi (t : Tr) : nz (phi t) = 1 := nz_of_ne (phi_ne t)

mutual
theorem size_W : ∀ l k : Tr, size (W l k) = size l + size k
  | leaf, k => by simp [W, size]
  | node leaf b, k => by simp only [W, size, size_W b k]; omega
  | node (node a1 a2) b, k => by
    simp only [W, size, size_W a1 (K a2), size_W b k, size_K a2]; omega
theorem size_K : ∀ r : Tr, size (K r) = size r + 1
  | leaf => by simp [K, size]
  | node a b => by simp only [K, size, size_W a (K b), size_K b]; omega
end

mutual
theorem valF_W : ∀ l k : Tr, k ≠ leaf → valF (W l k) = val l * 2 ^ (2 * size k) + valF k
  | leaf, k, _ => by simp [W, val]
  | node leaf b, k, hk => by
    have h1 := valF_W b k hk
    simp only [W, valF, val, size, nz_leaf, nz_node, nz_of_ne (W_ne b k hk), size_W, h1]
    ring
  | node (node a1 a2) b, k, hk => by
    have h1 := valF_W a1 (K a2) (K_ne a2)
    have h2 := valF_W b k hk
    have h3 := valF_K a2
    simp only [W, valF, val, size, nz_of_ne (W_ne b k hk), nz_of_ne (W_ne a1 (K a2) (K_ne a2)),
      size_W, size_K, h1, h2, h3]
    ring
theorem valF_K : ∀ r : Tr, valF (K r) = 2 * val r
  | leaf => by simp [K, valF, val, nz, size]
  | node a b => by
    have h1 := valF_W a (K b) (K_ne b)
    have h3 := valF_K b
    simp only [K, valF, val, size, nz_leaf, nz_node, nz_of_ne (W_ne a (K b) (K_ne b)), size_W, size_K, h1, h3]
    ring
end

theorem size_psi (l r : Tr) : size (psi (node l r)) = size l + size r + 1 := by
  simp only [psi_node, size_W, size_K]; omega

theorem size_psi' {t : Tr} (h : t ≠ leaf) : size (psi t) = size t := by
  cases t with
  | leaf => exact absurd rfl h
  | node l r => rw [size_psi]; rfl

theorem valF_psi (l r : Tr) :
    valF (psi (node l r)) = val l * 2 ^ (2 * (size r + 1)) + 2 * val r := by
  rw [psi_node, valF_W l (K r) (K_ne r), valF_K, size_K]

theorem size_phi : ∀ t : Tr, size (phi t) = size t + 1
  | leaf => rfl
  | node leaf q => by simp only [phi, size, size_phi q]; omega
  | node (node a b) q => by simp only [phi, size, size_phi q, size_psi]; omega

theorem valF_phi : ∀ t : Tr, valF (phi t) = 4 * val t
  | leaf => by simp [phi, valF, val, nz, size]
  | node leaf q => by
    have h := valF_phi q
    simp only [phi, valF, nz_phi, nz_leaf, size, val, h, size_phi]
    ring
  | node (node a b) q => by
    have h := valF_phi q
    simp only [phi, valF, nz_psi, nz_phi, size_psi, size_phi, valF_psi, h, val, size]
    ring

theorem size_step (t : Tr) : size (step t) = size t + 1 := by
  simp only [step, size_mirror, size_phi]

theorem size_Vs : ∀ n : ℕ, size (Vs n) = n + 3
  | 0 => rfl
  | n + 1 => by simp only [Vs, size_step, size_Vs n]

-- Rewriting rules for symbolic evaluation

theorem W_node_ne {a : Tr} (b k : Tr) (ha : a ≠ leaf) : W (node a b) k = node (psi a) (W b k) := by
  cases a with
  | leaf => exact absurd rfl ha
  | node a1 a2 => rfl

theorem phi_node_ne {p : Tr} (q : Tr) (hp : p ≠ leaf) : phi (node p q) = node (psi p) (phi q) := by
  cases p with
  | leaf => exact absurd rfl hp
  | node a b => rfl

theorem W_E1 : ∀ w : Tr, W w (node leaf leaf) = phi w
  | leaf => rfl
  | node leaf b => by simp only [W, phi, W_E1 b]
  | node (node a1 a2) b => by simp only [W, phi, psi_node, W_E1 b]

theorem K_eq {y : Tr} (hy : y ≠ leaf) : K y = node leaf (psi y) := by
  cases y with
  | leaf => exact absurd rfl hy
  | node a b => rfl

theorem mirror_eq_leaf {t : Tr} : mirror t = leaf ↔ t = leaf := by
  cases t <;> simp [mirror]

-- The frame and its 4-periodic evolution

def F0 (X Y : Tr) : Tr :=
  node (node leaf (node (node leaf leaf) (node (node X (node leaf leaf)) (node leaf leaf))))
    (node leaf (node (node (node (node leaf leaf) (node (node leaf leaf) leaf)) Y) leaf))

def F1 (X Y : Tr) : Tr :=
  node (node leaf (node (node leaf leaf) (node (node (node X leaf) (node leaf leaf)) (node leaf leaf))))
    (node (node leaf (node (node (node leaf (node (node leaf leaf) leaf)) Y) leaf)) leaf)

def F2 (X Y : Tr) : Tr :=
  node (node (node leaf leaf) (node (node X (node (node leaf (node leaf leaf)) leaf)) leaf))
    (node (node leaf (node (node (node leaf (node (node leaf leaf) leaf)) Y) leaf)) leaf)

def F3 (X Y : Tr) : Tr :=
  node (node (node leaf leaf) (node (node X (node (node leaf (node leaf leaf)) leaf)) leaf))
    (node leaf (node (node (node (node leaf leaf) (node (node leaf leaf) leaf)) Y) leaf))

theorem s01 (X Y : Tr) (hX : X ≠ leaf) (hY : Y ≠ leaf) :
    step (F0 X Y) = F1 (mirror (psi Y)) (mirror (psi X)) := by
  simp only [step, F0, F1, phi, psi_node, W, K, mirror, W_node_ne _ _ hX, W_node_ne _ _ hY,
    phi_node_ne _ hX, phi_node_ne _ hY, W_E1, K_eq hX, K_eq hY]

theorem s12 (X Y : Tr) (hX : X ≠ leaf) (hY : Y ≠ leaf) :
    step (F1 X Y) = F2 (mirror (phi Y)) (mirror (phi X)) := by
  simp only [step, F1, F2, phi, psi_node, W, K, mirror, W_node_ne _ _ hX, W_node_ne _ _ hY,
    phi_node_ne _ hX, phi_node_ne _ hY, W_E1, K_eq hX, K_eq hY]

theorem s23 (X Y : Tr) (hX : X ≠ leaf) (hY : Y ≠ leaf) :
    step (F2 X Y) = F3 (mirror (phi Y)) (mirror (psi X)) := by
  simp only [step, F2, F3, phi, psi_node, W, K, mirror, W_node_ne _ _ hX, W_node_ne _ _ hY,
    phi_node_ne _ hX, phi_node_ne _ hY, W_E1, K_eq hX, K_eq hY]

theorem s34 (X Y : Tr) (hX : X ≠ leaf) (hY : Y ≠ leaf) :
    step (F3 X Y) = F0 (node (mirror (psi Y)) leaf) (mirror (psi X)) := by
  simp only [step, F3, F0, phi, psi_node, W, K, mirror, W_node_ne _ _ hX, W_node_ne _ _ hY,
    phi_node_ne _ hX, phi_node_ne _ hY, W_E1, K_eq hX, K_eq hY]

def ext : Tr → Tr × Tr
  | node (node _ (node _ (node (node X _) _))) (node _ (node (node _ Y) _)) => (X, Y)
  | _ => (leaf, leaf)

def isF0 (t : Tr) : Bool :=
  decide (t = F0 (ext t).1 (ext t).2) && decide ((ext t).1 ≠ leaf) &&
    decide (size (ext t).2 = size (ext t).1 + 1)

theorem isF0_spec (t : Tr) (h : isF0 t = true) :
    ∃ X Y, t = F0 X Y ∧ X ≠ leaf ∧ size Y = size X + 1 := by
  simp only [isF0, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, _, h.1.1, h.1.2, h.2⟩

theorem isF0_659 : isF0 (Vs 659) = true := by decide +kernel

theorem frame_all : ∀ j : ℕ, ∃ X Y, Vs (659 + 4 * j) = F0 X Y ∧ X ≠ leaf ∧ size Y = size X + 1
  | 0 => isF0_spec _ isF0_659
  | j + 1 => by
    obtain ⟨X, Y, hV, hX, hs⟩ := frame_all j
    have hY : Y ≠ leaf := by
      intro h; subst h; simp [size] at hs
    have e : 659 + 4 * (j + 1) = (659 + 4 * j) + 1 + 1 + 1 + 1 := by ring
    refine ⟨node (mirror (psi (mirror (psi (mirror (phi (mirror (psi X)))))))) leaf,
      mirror (psi (mirror (phi (mirror (phi (mirror (psi Y))))))), ?_, (fun h => Tr.noConfusion h), ?_⟩
    · rw [e]
      simp only [Vs]
      rw [hV, s01 X Y hX hY, s12 _ _ (mirror_ne (psi_ne Y)) (mirror_ne (psi_ne X)),
        s23 _ _ (mirror_ne (phi_ne _)) (mirror_ne (phi_ne _)),
        s34 _ _ (mirror_ne (phi_ne _)) (mirror_ne (psi_ne _))]
    · simp only [size, size_mirror, size_psi' (mirror_ne (phi_ne _)), size_phi,
        size_psi' (mirror_ne (psi_ne _)), size_psi' hX, size_psi' hY, hs]

-- The center bit

theorem val_lt : ∀ t : Tr, val t < 2 ^ (2 * size t)
  | leaf => by simp [val]
  | node l r => by
    have h1 := val_lt l
    have h2 := val_lt r
    simp only [val, size]
    have e1 : 2 ^ (2 * size l + 2 * size r + 1) = 2 * 2 ^ (2 * size l) * 2 ^ (2 * size r) := by ring
    have e2 : 2 ^ (2 * size r + 1) = 2 * 2 ^ (2 * size r) := by ring
    have e3 : 2 ^ (2 * (size l + size r + 1)) = 4 * 2 ^ (2 * size l) * 2 ^ (2 * size r) := by ring
    rw [e1, e2, e3]
    have hb : 0 < 2 ^ (2 * size r) := by positivity
    have h4 : (val l + 1) * (2 * 2 ^ (2 * size r)) ≤ 2 ^ (2 * size l) * (2 * 2 ^ (2 * size r)) :=
      Nat.mul_le_mul_right _ h1
    nlinarith

theorem val_mod8 (l : Tr) {r : Tr} (hr : r ≠ leaf) : val (node l r) % 8 = val r % 8 := by
  cases r with
  | leaf => exact absurd rfl hr
  | node a b =>
    have e : val (node l (node a b)) = val (node a b) +
        8 * (2 ^ (2 * size l + 2 * (size a + size b)) + val l * 2 ^ (2 * (size a + size b))) := by
      simp only [val, size]; ring
    rw [e, Nat.add_mul_mod_self_left]

theorem bit_of (A B : Tr) (hs : size A = size B + 2) (hA : val A % 8 = 2) :
    (val (node (node A B) leaf) / 2 ^ (2 * size B + 3)) % 2 = 1 := by
  have hB := val_lt B
  set P := 2 ^ (2 * size B) with hP
  have hq : val A = 8 * (val A / 8) + 2 := by omega
  set q := val A / 8
  have key : val (node (node A B) leaf) = 8 * P * (24 * P + 4 * q + 1) + 2 * val B := by
    simp only [val, size, hs]
    rw [hq, hP]
    ring
  have e : 2 ^ (2 * size B + 3) = 8 * P := by rw [hP]; ring
  rw [key, e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega)]
  omega

-- Assembly

theorem a122245_Vs : ∀ n : ℕ, a122245 (n + 2) = val (node (Vs n) leaf)
  | 0 => by
    show a079946 (tbA082358 44) = _
    rw [tbA082358_44, a079946_val V1 (by decide)]
    rfl
  | n + 1 => by
    have ih := a122245_Vs n
    show a079946 (tbA082358 (a122245 (n + 2))) = _
    rw [ih, tbA082358, tbA082356_val (Vs n) (phi (Vs n)) (phi_ne _) (size_phi _) (valF_phi _),
      tbA057163_val _ (phi_ne _), a079946_val _ (mirror_ne (phi_ne _))]
    rfl

theorem center_164b : ((val (node (Vs 652) leaf) / 2 ^ (652 + 2 + 1)) % 2 == 1) = true := by decide +kernel
theorem center_164 : (val (node (Vs 652) leaf) / 2 ^ (652 + 2 + 1)) % 2 = 1 := beq_iff_eq.mp center_164b
theorem center_165b : ((val (node (Vs 656) leaf) / 2 ^ (656 + 2 + 1)) % 2 == 1) = true := by decide +kernel
theorem center_165 : (val (node (Vs 656) leaf) / 2 ^ (656 + 2 + 1)) % 2 = 1 := beq_iff_eq.mp center_165b

theorem main_proof (k : ℕ) (hk : 164 ≤ k) : a179776 k = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 164 := ⟨k - 164, by omega⟩
  unfold a179776 a179775
  rw [show 4 * (n + 164) - 2 = (4 * n + 652) + 2 by omega, a122245_Vs]
  rcases n with _ | _ | n
  · rw [show 4 * 0 + 652 = 652 from rfl]; exact center_164
  · rw [show 4 * (0 + 1) + 652 = 656 from rfl]; exact center_165
  · obtain ⟨X, Y, hV, hX, hs⟩ := frame_all n
    have hY : Y ≠ leaf := by
      intro h; subst h; simp [size] at hs
    have e1 : 4 * (n + 1 + 1) + 652 = (659 + 4 * n) + 1 := by ring
    have hsz := size_Vs ((659 + 4 * n) + 1)
    rw [e1]
    simp only [Vs] at hsz ⊢
    rw [hV, s01 X Y hX hY] at hsz ⊢
    have e2 : 659 + 4 * n + 1 + 2 + 1 =
        2 * size (node (node leaf (node (node (node leaf (node (node leaf leaf) leaf))
          (mirror (psi X))) leaf)) leaf) + 3 := by
      simp only [F1, size, size_mirror, size_psi' hX, size_psi' hY] at hsz ⊢
      omega
    rw [e2]
    apply bit_of
    · simp only [size, size_mirror, size_psi' hX, size_psi' hY]
      omega
    · rw [val_mod8 _ (by simp), val_mod8 _ (by simp), val_mod8 _ (by simp)]
      rfl

end Tr

end OMA.A179777Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179777.main :=
  OMA.A179777Proof.Tr.main_proof
