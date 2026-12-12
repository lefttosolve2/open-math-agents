import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
import Mathlib

/-!
# Dense families of triangles of one radius

Suppose no five sites have all ten radii distinct. Write D for the sum over
chords of 34 less the number of ordered pairs of different triangles through
the chord with equal radius. For a triangle family F put d(x) equal to the
number of its triangles containing x and Z(F) equal to the sum of d(x)².

The count below proves there is a family of at least 64 triangles at one
radius with 435120 Z(F) ≥ (18068580 + 1076 D) |F|. The proof uses only
general position, the cardinality and the absence of a suitable five.

* Splitting a rectangular hyperbola through its centre and using the theorem
  for ten asymmetric sites gives at most eighteen sites on the hyperbola.
  Thus each parallelogram has at most fourteen possible apices for fan
  cycles. Combining the two incidence bounds gives the improved constant.
* Removing a star of maximum degree m from a family of t triangles costs at
  most m² + 4m + 12(t − m) in Z. The four rows in RadiusEnergy.budget certify
  the induction for degree caps 13, 22, 31 and 36. For 1 ≤ t ≤ 63 the kernel
  checks the strict inequality 2 Z < 83 t.
* Choose the largest radius admitting a qualifying subfamily. Maximize
  435120 Z(F) − (18068580 + 1076 D) |F| among nonempty subfamilies at that
  radius. Adding and removing one triangle gives separated degree sums.
* For the remaining geometry, join two triangles if they share an edge.
  In the first case the graph is bipartite. In the second, color triangles
  by the parity of their number of interior sites. Every adjacent pair of
  the same color must touch a triangle of larger radius along an edge.

The incidence arguments adapt the merged sources cited at the relevant
blocks. The finite recurrence uses the star removal idea from the problem
discussion with squared degrees as the sole quantity.
-/

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R1
-- Credit: @thehalvo

/- Distinct circumradii on a rectangular conic. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H1.lean#L23-L1577 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
namespace OrderedSeven

private theorem split5 {A B C D E : Prop} (s : A ∨ B ∨ C ∨ D ∨ E)
    (a : A → False) (b : B → False) (c : C → False) (d : D → False) (e : E → False) : False :=
  s.elim a fun h => h.elim b fun h => h.elim c fun h => h.elim d e

set_option maxHeartbeats 2000000 in
private theorem collisions (f : ℕ → ℕ → ℕ → ℝ) (mono : (fun f : ℕ → ℕ → ℕ → ℝ => ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 7 ∧ d < e ∧ e < g ∧ g < 7 ∧ 4 ≤ g ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g) f)
    (no : ¬ ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ ((fun (f : ℕ → ℕ → ℕ → ℝ) (a b c d e : ℕ) => [f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]) f a b c d e).Nodup)
    (a b c d e : ℕ) (h : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) :
    f a b e = f a c d ∨ f a b e = f b c d ∨ f a c e = f b c d ∨ f a d e = f b c d ∨ f a d e = f b c e := by
  by_contra hn
  push Not at hn
  obtain ⟨g0,g1,g2,g3,g4⟩ := hn
  apply no
  refine ⟨a,b,c,d,e,h,?_⟩
  have n01 : f a b c ≠ f a b d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n02 : f a b c ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n03 : f a b c ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n04 : f a b c ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n05 : f a b c ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n06 : f a b c ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n07 : f a b c ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n08 : f a b c ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n09 : f a b c ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n12 : f a b d ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n13 : f a b d ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n14 : f a b d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n15 : f a b d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n16 : f a b d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n17 : f a b d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n18 : f a b d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n19 : f a b d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n24 : f a b e ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n25 : f a b e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n27 : f a b e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n28 : f a b e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n29 : f a b e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n34 : f a c d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n35 : f a c d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n36 : f a c d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n37 : f a c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n38 : f a c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n39 : f a c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n45 : f a c e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n47 : f a c e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n48 : f a c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n49 : f a c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n58 : f a d e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n59 : f a d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n67 : f b c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n68 : f b c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n69 : f b c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n78 : f b c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n79 : f b c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n89 : f b d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true]
  repeat' first | constructor | assumption

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem seven (f : ℕ → ℕ → ℕ → ℝ) (mono : (fun f : ℕ → ℕ → ℕ → ℝ => ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 7 ∧ d < e ∧ e < g ∧ g < 7 ∧ 4 ≤ g ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g) f) (unq : (fun f : ℕ → ℕ → ℕ → ℝ => ∀ i j k l a b : ℕ, (i < j ∧ j < k ∧ k < l ∧ l < 7 ∧ a < 7 ∧ b < 7 ∧ a ≠ b) →
    (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f i l a = (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f j k a → (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f i l b = (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f j k b → False) f) :
    ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ ((fun (f : ℕ → ℕ → ℕ → ℝ) (a b c d e : ℕ) => [f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]) f a b c d e).Nodup := by
  by_contra no
  have c01245 := collisions f mono no 0 1 2 4 5 (by decide)
  have c01246 := collisions f mono no 0 1 2 4 6 (by decide)
  have c01256 := collisions f mono no 0 1 2 5 6 (by decide)
  have c01345 := collisions f mono no 0 1 3 4 5 (by decide)
  have c01346 := collisions f mono no 0 1 3 4 6 (by decide)
  have c01356 := collisions f mono no 0 1 3 5 6 (by decide)
  have c01456 := collisions f mono no 0 1 4 5 6 (by decide)
  have c02345 := collisions f mono no 0 2 3 4 5 (by decide)
  have c02346 := collisions f mono no 0 2 3 4 6 (by decide)
  have c02356 := collisions f mono no 0 2 3 5 6 (by decide)
  have c02456 := collisions f mono no 0 2 4 5 6 (by decide)
  have c03456 := collisions f mono no 0 3 4 5 6 (by decide)
  have c12345 := collisions f mono no 1 2 3 4 5 (by decide)
  have c12346 := collisions f mono no 1 2 3 4 6 (by decide)
  have c12356 := collisions f mono no 1 2 3 5 6 (by decide)
  have c12456 := collisions f mono no 1 2 4 5 6 (by decide)
  have c13456 := collisions f mono no 1 3 4 5 6 (by decide)
  have c23456 := collisions f mono no 2 3 4 5 6 (by decide)
  have h016_026 := mono 0 1 6 0 2 6 (by decide)
  have h035_135 := mono 0 3 5 1 3 5 (by decide)
  have h035_045 := mono 0 3 5 0 4 5 (by decide)
  have h035_145 := mono 0 3 5 1 4 5 (by decide)
  have h035_245 := mono 0 3 5 2 4 5 (by decide)
  have h046_056 := mono 0 4 6 0 5 6 (by decide)
  have h145_245 := mono 1 4 5 2 4 5 (by decide)
  have h145_246 := mono 1 4 5 2 4 6 (by decide)
  have h134_235 := mono 1 3 4 2 3 5 (by decide)
  have h234_235 := mono 2 3 4 2 3 5 (by decide)
  have h126_136 := mono 1 2 6 1 3 6 (by decide)
  have h126_146 := mono 1 2 6 1 4 6 (by decide)
  have h034_035 := mono 0 3 4 0 3 5 (by decide)
  have h024_025 := mono 0 2 4 0 2 5 (by decide)
  have h124_234 := mono 1 2 4 2 3 4 (by decide)
  have h124_245 := mono 1 2 4 2 4 5 (by decide)
  have h235_245 := mono 2 3 5 2 4 5 (by decide)
  have h135_345 := mono 1 3 5 3 4 5 (by decide)
  have h245_345 := mono 2 4 5 3 4 5 (by decide)
  have h146_346 := mono 1 4 6 3 4 6 (by decide)
  have h015_026 := mono 0 1 5 0 2 6 (by decide)
  have h025_026 := mono 0 2 5 0 2 6 (by decide)
  have h125_135 := mono 1 2 5 1 3 5 (by decide)
  have h234_245 := mono 2 3 4 2 4 5 (by decide)
  have h046_146 := mono 0 4 6 1 4 6 (by decide)
  have h046_156 := mono 0 4 6 1 5 6 (by decide)
  have h134_234 := mono 1 3 4 2 3 4 (by decide)
  have h026_126 := mono 0 2 6 1 2 6 (by decide)
  have h026_136 := mono 0 2 6 1 3 6 (by decide)
  have h026_146 := mono 0 2 6 1 4 6 (by decide)
  have h146_156 := mono 1 4 6 1 5 6 (by decide)
  have h134_145 := mono 1 3 4 1 4 5 (by decide)
  have h134_245 := mono 1 3 4 2 4 5 (by decide)
  have h236_246 := mono 2 3 6 2 4 6 (by decide)
  have h036_136 := mono 0 3 6 1 3 6 (by decide)
  have h036_146 := mono 0 3 6 1 4 6 (by decide)
  have h146_246 := mono 1 4 6 2 4 6 (by decide)
  have h024_125 := mono 0 2 4 1 2 5 (by decide)
  have h124_125 := mono 1 2 4 1 2 5 (by decide)
  have h016_046 := mono 0 1 6 0 4 6 (by decide)
  have h025_125 := mono 0 2 5 1 2 5 (by decide)
  have h134_135 := mono 1 3 4 1 3 5 (by decide)
  have h025_046 := mono 0 2 5 0 4 6 (by decide)
  have h035_046 := mono 0 3 5 0 4 6 (by decide)
  have h045_046 := mono 0 4 5 0 4 6 (by decide)
  have h135_235 := mono 1 3 5 2 3 5 (by decide)
  have h126_236 := mono 1 2 6 2 3 6 (by decide)
  have h124_135 := mono 1 2 4 1 3 5 (by decide)
  have h016_036 := mono 0 1 6 0 3 6 (by decide)
  have h125_146 := mono 1 2 5 1 4 6 (by decide)
  have h135_145 := mono 1 3 5 1 4 5 (by decide)
  have h135_146 := mono 1 3 5 1 4 6 (by decide)
  have h015_016 := mono 0 1 5 0 1 6 (by decide)
  have h034_134 := mono 0 3 4 1 3 4 (by decide)
  have h026_036 := mono 0 2 6 0 3 6 (by decide)
  have h235_236 := mono 2 3 5 2 3 6 (by decide)
  have h136_146 := mono 1 3 6 1 4 6 (by decide)
  have h056_156 := mono 0 5 6 1 5 6 (by decide)
  have h246_346 := mono 2 4 6 3 4 6 (by decide)
  have h136_236 := mono 1 3 6 2 3 6 (by decide)
  have h036_046 := mono 0 3 6 0 4 6 (by decide)
  have h145_345 := mono 1 4 5 3 4 5 (by decide)
  have h136_346 := mono 1 3 6 3 4 6 (by decide)
  have h136_246 := mono 1 3 6 2 4 6 (by decide)
  have h034_235 := mono 0 3 4 2 3 5 (by decide)
  have h026_046 := mono 0 2 6 0 4 6 (by decide)
  have h025_035 := mono 0 2 5 0 3 5 (by decide)
  have h024_035 := mono 0 2 4 0 3 5 (by decide)
  have h124_134 := mono 1 2 4 1 3 4 (by decide)
  have h024_034 := mono 0 2 4 0 3 4 (by decide)
  have h024_134 := mono 0 2 4 1 3 4 (by decide)
  have h125_235 := mono 1 2 5 2 3 5 (by decide)
  have h036_056 := mono 0 3 6 0 5 6 (by decide)
  have h036_156 := mono 0 3 6 1 5 6 (by decide)
  have h134_236 := mono 1 3 4 2 3 6 (by decide)
  have h124_236 := mono 1 2 4 2 3 6 (by decide)
  have h025_135 := mono 0 2 5 1 3 5 (by decide)
  have h016_056 := mono 0 1 6 0 5 6 (by decide)
  have h024_135 := mono 0 2 4 1 3 5 (by decide)
  have h235_345 := mono 2 3 5 3 4 5 (by decide)
  have h034_045 := mono 0 3 4 0 4 5 (by decide)
  have h034_145 := mono 0 3 4 1 4 5 (by decide)
  have h045_245 := mono 0 4 5 2 4 5 (by decide)
  have h235_246 := mono 2 3 5 2 4 6 (by decide)
  have h235_346 := mono 2 3 5 3 4 6 (by decide)
  have h135_245 := mono 1 3 5 2 4 5 (by decide)
  have h236_346 := mono 2 3 6 3 4 6 (by decide)
  have h025_045 := mono 0 2 5 0 4 5 (by decide)
  have h125_245 := mono 1 2 5 2 4 5 (by decide)
  have h234_345 := mono 2 3 4 3 4 5 (by decide)
  have h015_025 := mono 0 1 5 0 2 5 (by decide)
  have h125_236 := mono 1 2 5 2 3 6 (by decide)
  have h025_145 := mono 0 2 5 1 4 5 (by decide)
  have h026_156 := mono 0 2 6 1 5 6 (by decide)
  have h124_235 := mono 1 2 4 2 3 5 (by decide)
  have h015_046 := mono 0 1 5 0 4 6 (by decide)
  have h046_246 := mono 0 4 6 2 4 6 (by decide)
  have h046_256 := mono 0 4 6 2 5 6 (by decide)
  have h045_145 := mono 0 4 5 1 4 5 (by decide)
  have h025_126 := mono 0 2 5 1 2 6 (by decide)
  have h135_236 := mono 1 3 5 2 3 6 (by decide)
  exact (split5 c02356
    (fun e0 => (split5 c01356
      (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e0) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_135) e))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_246) e))))
        (fun e2 => (split5 c01256
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e4 => (split5 c12356
              (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_136) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_146) (Eq.symm e)))
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                  (fun e7 => (split5 c03456
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                      (fun e9 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e3) e9) e2))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
                  (fun e7 => (split5 c01246
                    (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                    (fun e => (unq 0 2 4 6 1 3 (by decide) e e7))
                    (fun e8 => (split5 c01245
                      (fun e9 => (unq 1 2 4 5 0 3 (by decide) e9 (Eq.trans (Eq.symm e1) e7)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e8) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (split5 c03456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                        (fun e10 => (unq 1 3 5 6 2 4 (by decide) e5 (Eq.trans (Eq.symm e2) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e6) e))))))
              (fun e => (unq 1 2 5 6 0 3 (by decide) e3 e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e4)) h046_156) (Eq.symm e)))
              (fun e5 => (split5 c02346
                (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                (fun e6 => (split5 c12346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e6)) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e6 => (split5 c12346
                  (fun e7 => (split5 c12456
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_145) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_156) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h236_246) e))))
                  (fun e7 => (unq 2 3 5 6 0 1 (by decide) e0 (Eq.trans (Eq.trans e7 (Eq.symm e6)) e1)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))))))
            (fun e4 => (unq 1 2 5 6 0 4 (by decide) e3 (Eq.trans (Eq.symm e2) e4)))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e => (unq 0 2 5 6 1 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
                (fun e6 => (split5 c01245
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (split5 c12346
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e8)) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_136) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_146) (Eq.symm e)))
                      (fun e9 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.trans (Eq.symm e9) (Eq.symm e2)) e4)))))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (unq 0 2 4 5 1 3 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e => (unq 0 1 4 5 2 6 (by decide) e e2))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e3) h016_036) e5) (Eq.symm e)))))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_146 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_146 (Eq.symm e2)) (Eq.symm e)))))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_146) e))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e3 => (split5 c03456
            (fun e4 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_136) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_146) (Eq.symm e)))
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c01346
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (unq 0 1 5 6 3 4 (by decide) (Eq.trans e4 e9) e2))))
                    (fun e => (unq 0 3 4 6 1 2 (by decide) e e5))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_145 (Eq.symm e2)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e6)) h146_156) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h146_156) (Eq.symm e)))))))
              (fun e => (unq 0 2 4 6 3 5 (by decide) e e3))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c12346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e1) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_146) (Eq.symm e)))
                    (fun e8 => (split5 c12456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.trans (Eq.symm e2) e5) h234_235) (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h235_245) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h136_146) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h056_156) (Eq.symm e)))
                      (fun e9 => (split5 c13456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e2) h046_056) e1) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e3) h245_345) e))
                        (fun e => (unq 1 3 5 6 2 4 (by decide) e7 e))
                        (fun e10 => (unq 2 3 5 6 0 4 (by decide) e0 (Eq.trans (Eq.symm e9) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h246_346) e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e3)) h056_156) (Eq.symm e)))
                  (fun e7 => (unq 1 2 3 5 4 6 (by decide) (Eq.trans (Eq.symm e2) e5) e7))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h045_046 e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e2) h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e3 h245_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))))
    (fun e0 => (split5 c12346
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_136) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_146) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans_eq h034_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_036) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e1) e))))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e2)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                        (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                        (fun e10 => (split5 c01456
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
                          (fun e => (unq 0 1 5 6 2 4 (by decide) e5 e))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h145_246 (Eq.symm e10)) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h146_246 (Eq.symm e10)) (Eq.symm e)))))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e7))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e6) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e6) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e6) e1) h035_045) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e9 => (unq 1 3 4 5 0 2 (by decide) e9 (Eq.trans (Eq.symm e5) e2)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e6) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e2)) e5) (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h125_135) e))))))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e5)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_056) (Eq.symm e)))))
            (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e3)) (Eq.symm e)))
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_236 (Eq.symm e2)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e2)) (Eq.symm e)))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_236 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e2)) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h126_236 (Eq.symm e2)) h046_056) (Eq.symm e)))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_146) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_146) (Eq.symm e)))))
          (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_156) (Eq.symm e)))))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_056) (Eq.symm e)))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e2) e))))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e2 => (split5 c01346
          (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e2) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h034_134) e))
          (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c01346
            (fun e4 => (split5 c12356
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
                    (fun e8 => (split5 c01456
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_045) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_145) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h145_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h145_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e2 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
                  (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                  (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                  (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                  (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e4) e6) (Eq.trans e0 (Eq.symm e5))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))
            (fun e => (unq 0 3 4 6 1 2 (by decide) e e2))
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))))
    (fun e0 => (split5 c03456
      (fun e1 => (split5 c02456
        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e1) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h045_245) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_246) e))))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e0) h235_345) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_346) e))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c12356
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c01456
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_145) e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e6) h045_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e5 h145_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e5) h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e5 h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c01345
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                  (fun e => (unq 0 1 4 5 3 6 (by decide) e e5))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01346
                      (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h035_045) e7) e))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h025_026) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e9) h134_234) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h134_234) e))
                        (fun e10 => (unq 1 2 4 5 0 3 (by decide) e6 (Eq.trans (Eq.trans (Eq.symm e2) (Eq.symm e4)) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h126_236) e))))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h045_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h126_136) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_235) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e4) e2) e))))
                (fun e6 => (split5 c03456
                  (fun e7 => (split5 c02456
                    (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e7) h045_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                    (fun e8 => (unq 3 4 5 6 0 2 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e4) e2) h135_345) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                  (fun e7 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e5) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                (fun e => (unq 0 1 4 5 2 6 (by decide) e e5))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h124_125 (Eq.symm e3)) e1) h035_045) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h035_045) (Eq.symm e)))))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e10 => (split5 c03456
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) h026_036) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e10) h245_345) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e10 h245_345) e))
                          (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                          (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e8))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e5) e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e5) h045_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e6 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.symm e0) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_345) e))
              (fun e5 => (split5 c02456
                (fun e6 => (unq 2 4 5 6 0 3 (by decide) e6 (Eq.trans (Eq.symm e0) e5)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_136 e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c03456
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e9) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_245) e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_345) e))
                      (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e2 (Eq.trans (Eq.symm e4) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_145) e))
            (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c12456
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_245) e))
              (fun e => (unq 1 2 5 6 0 4 (by decide) e2 e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h056_156 e5) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_156 e5) h245_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_156 e5) h245_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                (fun e6 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e2) e6) e4))
                (fun e6 => (split5 c01245
                  (fun e => (unq 1 2 4 5 0 6 (by decide) e e5))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e6) e))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_025 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_135) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_026 e6) h124_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_235) e))))
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h125_135) (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e9 => (split5 c02346
                        (fun e10 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e10) e6) (Eq.trans e1 (Eq.symm e3))))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_234) e))
                        (fun e10 => (unq 1 2 4 5 3 6 (by decide) (Eq.trans (Eq.symm e1) e10) e5))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e9)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 (Eq.symm e1)) h036_046) (Eq.symm e)))))))))
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_146) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e6 => (split5 c12456
                  (fun e7 => (unq 1 2 3 4 5 6 (by decide) (Eq.trans (Eq.symm e7) e3) e4))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_156) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e => (unq 1 2 4 5 0 6 (by decide) e e7))
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_016) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_026) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e3 h235_245) (Eq.symm e6)) (Eq.symm e)))))
                    (fun e8 => (unq 0 1 4 5 2 6 (by decide) e8 (Eq.trans e0 (Eq.symm e4))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h125_135 (Eq.symm e1)) e5) (Eq.symm e)))))))
                (fun e6 => (unq 1 2 5 6 0 4 (by decide) e2 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e5 => (split5 c23456
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_246) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_256) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c12456
                    (fun e => (unq 2 4 5 6 0 1 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_156) (Eq.symm e)))
                    (fun e8 => (split5 c12345
                      (fun e => (unq 2 3 4 5 1 6 (by decide) e e6))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e10 => (unq 0 1 5 6 2 3 (by decide) (Eq.trans e10 (Eq.symm e9)) e1))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 1 2 4 5 3 6 (by decide) e e8))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h045_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h135_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 2 4 5 6 0 1 (by decide) e7 (Eq.trans e3 (Eq.symm e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))))
              (fun e5 => (unq 1 3 5 6 2 4 (by decide) e3 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e5)))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e => (unq 1 2 5 6 0 3 (by decide) e2 e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_046) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e1) h036_046) e3) (Eq.symm e)))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_136) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_345) e))
                (fun e6 => (unq 1 3 5 6 2 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) e3) (Eq.symm e)))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e6) h025_125) (Eq.symm e2)) (Eq.symm e)))
                  (fun e7 => (unq 2 3 4 5 0 1 (by decide) e6 (Eq.trans (Eq.symm e2) e7)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h126_136) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_126 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h035_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h136_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_345) e))
                (fun e6 => (split5 c02456
                  (fun e7 => (unq 2 4 5 6 0 3 (by decide) e7 (Eq.trans (Eq.symm e0) e6)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e6)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))))
        (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_236 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e0)) (Eq.symm e))))))
end OrderedSeven

namespace HyperbolaEight

lemma rotate (x y z : ℝ) : (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) x y z = (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) y z x := by
  dsimp only; congr 1 <;> ring

set_option maxHeartbeats 1000000 in
lemma model {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    4 * (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) a ((a+b+c+(a*b*c)⁻¹)/2) ((a⁻¹+b⁻¹+c⁻¹+a*b*c)/2) =
    (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (a^2) (b^2) (c^2) := by
  field_simp
  ring

lemma chord {a b h k u v : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    (p : (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) a h k = (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) b h k) (q : (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) a u v = (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) b u v) :
    (h-u)*a*b = k-v := by
  have t : (a-b)*((h-u)*a*b-(k-v)) = 0 := by
    calc _ = -(a*b)/2 * (((fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) a h k - (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) b h k) - ((fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) a u v - (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) b u v)) := by
              field_simp
              ring
         _ = 0 := by rw [p,q]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ab))

lemma radius {a b c h k R : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ea : (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) a h k = R) (eb : (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) b h k = R) (ec : (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) c h k = R) :
    4*R = (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (a^2) (b^2) (c^2) := by
  let u := (a+b+c+(a*b*c)⁻¹)/2
  let v := (a⁻¹+b⁻¹+c⁻¹+a*b*c)/2
  have A : 4 * (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) a u v = (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (a^2) (b^2) (c^2) := model ha hb hc
  have B := model hb hc ha
  have C := model hc ha hb
  rw [show (b+c+a+(b*c*a)⁻¹)/2 = u from by unfold u; ring,
      show (b⁻¹+c⁻¹+a⁻¹+b*c*a)/2 = v from by unfold v; ring,
      ← rotate (a^2) (b^2) (c^2)] at B
  rw [show (c+a+b+(c*a*b)⁻¹)/2 = u from by unfold u; ring,
      show (c⁻¹+a⁻¹+b⁻¹+c*a*b)/2 = v from by unfold v; ring,
      rotate (c^2) (a^2) (b^2)] at C
  have d := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hb ab (ea.trans eb.symm) (by linarith)
  have e := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hc ac (ea.trans ec.symm) (by linarith)
  have hu : h = u := by
    have : (h-u)*(a*(b-c)) = 0 := by linear_combination d - e
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero ha (sub_ne_zero.mpr bc)))
  have kv : k = v := by rw [hu] at d; linarith
  rw [← ea,hu,kv,A]
end HyperbolaEight

/- Two different apex parameters cannot balance the same two disjoint pairs. -/
namespace HyperbolaEight

set_option maxHeartbeats 800000 in
lemma difference {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) x y a - (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) z w a - ((fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) x y b - (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) z w b) =
    (a-b)*(x*y-z*w)*(1+1/(a*b*x*y*z*w)) := by
  field_simp
  ring

lemma balance {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (xz : x < z) (xw : x < w) (ab : a ≠ b)
    (ea : (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) x y a = (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) z w a) (eb : (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) x y b = (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) z w b) : False := by
  have prod : x*y = z*w := by
    have d := difference hx hy hz hw ha hb
    rw [ea,eb,sub_self,sub_self,sub_self] at d
    have h : 0 < 1+1/(a*b*x*y*z*w) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_right h.ne')).resolve_left
      (sub_ne_zero.mpr ab))
  have e : (1+y*a)*(1+a*x) = (1+w*a)*(1+a*z) := by
    dsimp only at ea
    rw [prod,mul_assoc (1+z*w),mul_assoc (1+z*w)] at ea
    exact mul_left_cancel₀ (show 1+z*w ≠ 0 by positivity)
      ((div_left_inj' (show z*w*a ≠ 0 by positivity)).mp ea)
  have sum : x+y = z+w := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination e - a^2 * prod
  have t : (z-x)*(w-x) = 0 := by linear_combination x * sum - prod
  exact (mul_pos (sub_pos.mpr xz) (sub_pos.mpr xw)).ne' t

end HyperbolaEight

open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

lemma step4 {x u y z : ℝ} (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (hu : x < u)
    (h : 1 < x*u*y*z) : (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) x y z < (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) u y z := by
  have up : 0 < u := xp.trans hu
  have D : (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) u y z - (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) x y z =
      (u-x)*(1+y*z)*(x*u*y*z-1)/(x*u*y*z) := by
    field_simp
    ring
  apply sub_pos.mp
  rw [D]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hu) (by positivity)) (sub_pos.mpr h)) (by positivity)

end HyperbolaEight

/- Lifting the seven-parameter certificate to a plane configuration. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

set_option maxHeartbeats 1500000 in
lemma of_ordered7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (sel : ∀ i < 7, p i ∈ X)
    (inj : ∀ i j, i < j → j < 7 → p i ≠ p j)
    (f : ℕ → ℕ → ℕ → ℝ) (mono : (fun f : ℕ → ℕ → ℕ → ℝ => ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 7 ∧ d < e ∧ e < g ∧ g < 7 ∧ 4 ≤ g ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g) f) (unq : (fun f : ℕ → ℕ → ℕ → ℝ => ∀ i j k l a b : ℕ, (i < j ∧ j < k ∧ k < l ∧ l < 7 ∧ a < 7 ∧ b < 7 ∧ a ≠ b) →
    (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f i l a = (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f j k a → (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f i l b = (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f j k b → False) f) (val : ℝ → ℝ)
    (spec : ∀ i j k, i < j → j < k → k < 7 → ∀ r,
      OnCircleOfRadius {p i,p j,p k} r → f i j k = val r) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,c,d,e,hab,hgood⟩ := OrderedSeven.seven f mono unq
  obtain ⟨col,track,-⟩ := Erdos827RefinedGeo.radius_coloring X gp
  let Y : Finset ℝ² := {p a,p b,p c,p d,p e}
  have yx : Y ⊆ X := by
    intro x hx
    simp only [Y, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply sel <;> omega
  have y5 : Y.card = 5 := by
    have hab0 := inj a b (by omega) (by omega)
    have hac0 := inj a c (by omega) (by omega)
    have had0 := inj a d (by omega) (by omega)
    have hae0 := inj a e (by omega) (by omega)
    have hbc0 := inj b c (by omega) (by omega)
    have hbd0 := inj b d (by omega) (by omega)
    have hbe0 := inj b e (by omega) (by omega)
    have hcd0 := inj c d (by omega) (by omega)
    have hce0 := inj c e (by omega) (by omega)
    have hde0 := inj d e (by omega) (by omega)
    simp [Y, hab0,hac0,had0,hae0,hbc0,hbd0,hbe0,hcd0,hce0,hde0]
  let g : Finset ℝ² → ℝ := fun T => val (col T)
  have member (i j k : ℕ) (h : i < j ∧ j < k ∧ k < 7 ∧ p i ∈ Y ∧ p j ∈ Y ∧ p k ∈ Y) :
      f i j k ∈ (Y.powersetCard 3).image g := by
    have sub : ({p i,p j,p k} : Finset ℝ²) ⊆ Y := by
      exact insert_subset h.2.2.2.1 (insert_subset h.2.2.2.2.1 (singleton_subset_iff.mpr h.2.2.2.2.2))
    have sz : ({p i,p j,p k} : Finset ℝ²).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,inj i j (by omega) (by omega),inj i k (by omega) (by omega),
        inj j k (by omega) (by omega),rfl⟩
    refine mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨sub,sz⟩,?_⟩
    exact (spec i j k h.1 h.2.1 h.2.2.1 _ ((track _ (sub.trans yx) sz _).mp rfl)).symm
  have sub : ((fun (f : ℕ → ℕ → ℕ → ℝ) (a b c d e : ℕ) => [f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]) f a b c d e).toFinset ⊆ (Y.powersetCard 3).image g := by
    intro u hu
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact member a b c (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member c d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup hgood] at size
  have ninj : Set.InjOn g (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_powersetCard, y5]
    exact size
  refine ⟨Y,yx,y5,?_⟩
  intro T ty U uy t3 u3 diff r hr hs
  apply diff
  exact ninj (mem_powersetCard.mpr ⟨ty,t3⟩) (mem_powersetCard.mpr ⟨uy,u3⟩)
    (congrArg val (((track T (ty.trans yx) t3 r).mpr hr).trans
      ((track U (uy.trans yx) u3 r).mpr hs).symm))

end HyperbolaEight

namespace HyperbolaEight

lemma placed7 (q : ℕ → ℝ) (i j a : ℕ) :
    (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) (fun i j k => (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q i) (q j) (q k)) i j a =
      (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q i) (q j) (q a) := by
  dsimp only
  split_ifs
  · exact rotate _ _ _
  · change (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q i) (q a) (q j) = (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q i) (q j) (q a)
    dsimp only; congr 1 <;> ring
  · rfl

lemma unique7 (q : ℕ → ℝ) (hp : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j) :
    (fun f : ℕ → ℕ → ℕ → ℝ => ∀ i j k l a b : ℕ, (i < j ∧ j < k ∧ k < l ∧ l < 7 ∧ a < 7 ∧ b < 7 ∧ a ≠ b) →
    (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f i l a = (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f j k a → (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f i l b = (fun (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) => if a < i then f a i j else if a < j then f i a j else f i j a) f j k b → False) (fun i j k => (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q i) (q j) (q k)) := by
  intro i j k l a b h ea eb
  simp only [placed7] at ea eb
  have ne : q a ≠ q b := by
    rcases lt_or_gt_of_ne (show a ≠ b by omega) with r|r
    · exact (lt _ _ r (by omega)).ne
    · exact (lt _ _ r (by omega)).ne'
  exact balance (hp i (by omega)) (hp l (by omega)) (hp j (by omega)) (hp k (by omega))
    (hp a (by omega)) (hp b (by omega)) (lt _ _ (by omega) (by omega))
    (lt _ _ (by omega) (by omega)) ne ea eb

set_option maxHeartbeats 1200000 in
lemma increasing7 (q : ℕ → ℝ) (pos : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j)
    (start : 1 < q 0*q 1*q 2*q 4) :
    (fun f : ℕ → ℕ → ℕ → ℝ => ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 7 ∧ d < e ∧ e < g ∧ g < 7 ∧ 4 ≤ g ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g) (fun i j k => (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q i) (q j) (q k)) := by
  have wk : ∀ i j, i ≤ j → j < 7 → q i ≤ q j := by
    intro i j h hj
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (lt i j h hj).le
  have four : ∀ i j k l, i < j → j < k → k < l → l < 7 → 4 ≤ l → 1 < q i*q j*q k*q l := by
    intro i j k l a b c d lb
    have p0 := pos 0 (by decide)
    have p1 := pos 1 (by decide)
    have p2 := pos 2 (by decide)
    have p4 := pos 4 (by decide)
    exact start.trans_le (mul_le_mul (mul_le_mul (mul_le_mul (wk 0 i (by omega) (by omega))
      (wk 1 j (by omega) (by omega)) p1.le (pos i (by omega)).le)
      (wk 2 k (by omega) (by omega)) p2.le (mul_pos (pos i (by omega)) (pos j (by omega))).le)
      (wk 4 l (by omega) d) p4.le
      (mul_pos (mul_pos (pos i (by omega)) (pos j (by omega))) (pos k (by omega))).le)
  intro a b c d e g H
  have A : c = g ∨ (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q a) (q b) (q c) < (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q a) (q b) (q g) := by
    rcases eq_or_ne c g with h|h
    · exact Or.inl h
    right
    rw [← rotate (q c) (q a) (q b),← rotate (q g) (q a) (q b)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt c g (by omega) (by omega))
    convert four a b c g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have B : b = e ∨ (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q a) (q b) (q g) < (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q a) (q e) (q g) := by
    rcases eq_or_ne b e with h|h
    · exact Or.inl h
    right
    rw [rotate (q a) (q b) (q g),rotate (q a) (q e) (q g)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt b e (by omega) (by omega))
    convert four a b e g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have C : a = d ∨ (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q a) (q e) (q g) < (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q d) (q e) (q g) := by
    rcases eq_or_ne a d with h|h
    · exact Or.inl h
    exact Or.inr (step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt a d (by omega) (by omega)) (four a d e g (by omega) (by omega) (by omega) (by omega) (by omega) ))
  rcases A with rfl|A <;> rcases B with rfl|B <;> rcases C with rfl|C
  · omega
  all_goals first | assumption | exact A.trans B | exact A.trans C | exact B.trans C | exact (A.trans B).trans C

set_option maxHeartbeats 1200000 in
theorem selected7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (ps : ∀ i < 7, p i ∈ X) (t : ℝ² → ℝ) (A : ℝ)
    (nz0 : ∀ i < 7, t (p i) ≠ 0)
    (lt : ∀ i j, i < j → j < 7 → (t (p i))^2 < (t (p j))^2)
    (start : 1 < (t (p 0))^2*(t (p 1))^2*(t (p 2))^2*(t (p 4))^2)
    (metric : ∀ z : ℝ², ∃ h k : ℝ, ∀ i < 7, (fun x h k : ℝ => (x-h)^2 + (x⁻¹-k)^2) (t (p i)) h k = A*dist (p i) z^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let q := fun i => (t (p i))^2
  have ne : ∀ i j, i < j → j < 7 → t (p i) ≠ t (p j) :=
    fun i j ij j8 e => (lt i j ij j8).ne (congrArg (fun z : ℝ => z^2) e)
  refine of_ordered7 gp p ps (fun i j ij j8 e => ne i j ij j8 (congrArg t e))
    (fun i j k => (fun x y z : ℝ => (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)) (q i) (q j) (q k))
    (increasing7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt start)
    (unique7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt)
    (fun r => 4*(A*r^2)) ?_
  intro i j k ij jk k8 r circ
  obtain ⟨o,ho⟩ := circ
  obtain ⟨h,l,metric'⟩ := metric o
  symm
  apply radius (h:=h) (k:=l) (nz0 i (by omega)) (nz0 j (by omega)) (nz0 k k8)
    (ne i j ij (by omega)) (ne i k (ij.trans jk) k8) (ne j k jk k8)
  · rw [metric' i (by omega),ho _ (by simp)]
  · rw [metric' j (by omega),ho _ (by simp)]
  · rw [metric' k k8,ho _ (by simp)]

end HyperbolaEight
namespace HyperbolaEight

lemma from_image (T : Finset ℝ²) (v : ℝ² → ℝ) {n : ℕ} (big : n ≤ (T.image v).card) :
    ∃ p : ℕ → ℝ², (∀ i < n, p i ∈ T) ∧ (∀ i j, i < j → j < n → v (p i) < v (p j)) := by
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq big
  have pre : ∀ i : Fin n, ∃ x ∈ T, v x = W.orderEmbOfFin wc i :=
    fun i => mem_image.mp (ws (W.orderEmbOfFin_mem wc i))
  choose b bt bv using pre
  let p : ℕ → ℝ² := fun i => if h : i < n then b ⟨i,h⟩ else 0
  refine ⟨p,fun i h => by simpa [p,h] using bt ⟨i,h⟩,?_⟩
  intro i j ij jn
  have ilt := ij.trans jn
  change v (p i) < v (p j)
  simp only [p, dif_pos ilt, dif_pos jn, bv]
  exact (W.orderEmbOfFin wc).strictMono (show (⟨i,ilt⟩ : Fin n) < ⟨j,jn⟩ from ij)

set_option maxHeartbeats 1600000 in
lemma ten_image {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (u v : ℝ² → ℝ) (card : 10 ≤ (S.image (fun p => u p ^ 2)).card) {A : ℝ} (_pos : 0 < A)
    (hyp : ∀ x ∈ S, u x * v x = 1)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = A*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have inv : ∀ x ∈ S, (u x)⁻¹ = v x := fun x hx => inv_eq_of_mul_eq_one_right (hyp x hx)
  obtain ⟨p,ps,lt⟩ := from_image S (fun p => u p ^ 2) card
  let q := fun i => (u (p i))^2
  have un : ∀ i < 10, u (p i) ≠ 0 := fun i hi => left_ne_zero_of_mul ((hyp _ (ps i hi)).trans_ne one_ne_zero)
  have qp : ∀ i < 10, 0 < q i := fun i h => sq_pos_of_ne_zero (un i h)
  have eqv : ∀ i < 10, (v (p i))^2 = (q i)⁻¹ := by
    intro i hi
    rw [← inv _ (ps i hi),inv_pow]
  by_cases high : 1 < q 3*q 4*q 5*q 7
  · refine selected7 gp (fun i => p (i+3)) (fun i h => sx (ps _ (by omega))) u A
      (fun i h => un _ (by omega)) (fun i j ij j8 => lt _ _ (by omega) (by omega)) high ?_
    intro z
    refine ⟨u z,v z,?_⟩
    intro i hi
    dsimp only
    rw [inv _ (ps (i+3) (by omega)),iso]
  · have low : q 2*q 4*q 5*q 6 < 1 := by
      have h : q 2 < q 3 := lt _ _ (by decide) (by decide)
      have h' : q 6 < q 7 := lt _ _ (by decide) (by decide)
      have z := mul_pos (qp 4 (by decide)) (qp 5 (by decide))
      have a := mul_lt_mul_of_pos_right h (mul_pos z (qp 6 (by decide)))
      have b := mul_lt_mul_of_pos_left h' (mul_pos (qp 3 (by decide)) z)
      linarith
    refine selected7 gp (fun i => p (6-i)) (fun i h => sx (ps _ (by omega))) v A
      (fun i h => right_ne_zero_of_mul ((hyp _ (ps (6-i) (by omega))).trans_ne one_ne_zero)) ?_ ?_ ?_
    · intro i j ij j8
      rw [eqv _ (by omega),eqv _ (by omega)]
      exact (inv_lt_inv₀ (qp _ (by omega)) (qp _ (by omega))).mpr
        (lt (6-j) (6-i) (by omega) (by omega))
    · change 1 < (v (p 6))^2*(v (p 5))^2*(v (p 4))^2*(v (p 2))^2
      rw [eqv 6 (by decide),eqv 5 (by decide),eqv 4 (by decide),eqv 2 (by decide),
        ← mul_inv_rev,← mul_inv_rev,← mul_inv_rev,← mul_assoc,← mul_assoc]
      have zp := mul_pos (mul_pos (mul_pos (qp 2 (by decide)) (qp 4 (by decide))) (qp 5 (by decide))) (qp 6 (by decide))
      exact (one_lt_inv₀ zp).mpr low
    · intro z
      refine ⟨v z,u z,?_⟩
      intro i hi
      dsimp only
      rw [← inv _ (ps (6-i) (by omega)),inv_inv,inv _ (ps (6-i) (by omega)),add_comm,iso]

end HyperbolaEight

namespace ConicSelection

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.lean (via LTS Wiki)
lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

lemma collinear_le_two {X : Finset ℝ²} (hNT : NonTrilinear (X : Set ℝ²))
    {α β γ : ℝ} (hnz : α ^ 2 + β ^ 2 ≠ 0) :
    (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card ≤ 2 := by
  by_contra h3
  push Not at h3
  obtain ⟨S, hSX, hS3⟩ := exists_subset_card_eq
    (by omega : 3 ≤ (X.filter (fun z : ℝ² => α * z 0 + β * z 1 + γ = 0)).card)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hSeq⟩ := card_eq_three.mp hS3
  have hz₁ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₁ ∈ S))
  have hz₂ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₂ ∈ S))
  have hz₃ := mem_filter.mp (hSX (by rw [hSeq]; simp : z₃ ∈ S))
  apply hNT hz₁.1 hz₂.1 hz₃.1 h12 h23 h13
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    have hdet : (z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0) = 0 := by
      have e1 : α * (z₂ 0 - z₁ 0) + β * (z₂ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₂.2]
      have e2 : α * (z₃ 0 - z₁ 0) + β * (z₃ 1 - z₁ 1) = 0 := by linarith [hz₁.2, hz₃.2]
      have idA : α * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₃ 1 - z₁ 1) * e1 - (z₂ 1 - z₁ 1) * e2
      have idB : β * ((z₂ 0 - z₁ 0) * (z₃ 1 - z₁ 1) - (z₂ 1 - z₁ 1) * (z₃ 0 - z₁ 0)) = 0 := by
        linear_combination (z₂ 0 - z₁ 0) * e2 - (z₃ 0 - z₁ 0) * e1
      rcases eq_or_ne α 0 with rfl | ha
      · have hb : β ≠ 0 := by intro hb; rw [hb] at hnz; simp at hnz
        exact (mul_eq_zero.mp idB).resolve_left hb
      · exact (mul_eq_zero.mp idA).resolve_left ha
    refine ⟨z₁, z₂ - z₁, fun w hw => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | hw3
    · refine ⟨0, by simp⟩
    · refine ⟨1, by simp⟩
    · rw [hw3]
      have nz21 : (z₂ 0 - z₁ 0) ^ 2 + (z₂ 1 - z₁ 1) ^ 2 ≠ 0 := ne_sq_sum_ne_zero h12.symm
      rcases ne_or_eq (z₂ 0 - z₁ 0) 0 with hdx | hdx
      · refine ⟨(z₃ 0 - z₁ 0) / (z₂ 0 - z₁ 0), ?_⟩
        apply ext2
        · simp [vadd_eq_add]; field_simp; ring
        · simp [vadd_eq_add]; field_simp; linarith
      · have hdy : z₂ 1 - z₁ 1 ≠ 0 := by
          intro hdy; rw [hdx, hdy] at nz21; simp at nz21
        have hdx3 : z₃ 0 - z₁ 0 = 0 := by
          rw [hdx] at hdet; simp at hdet
          exact hdet.resolve_left hdy
        refine ⟨(z₃ 1 - z₁ 1) / (z₂ 1 - z₁ 1), ?_⟩
        apply ext2
        · simp [vadd_eq_add, hdx]; linarith
        · simp [vadd_eq_add]; field_simp; ring

lemma factor {A B C : ℝ} (nd : A^2+B^2 ≠ 0) :
    ∃ u v K : ℝ, 0 < u^2+v^2 ∧ ∀ x y : ℝ, A*(x^2-y^2)+B*(2*x*y)=C →
      (u*x+v*y)*(v*x-u*y)=K := by
  rcases eq_or_ne A 0 with rfl | h
  · have bn : B ≠ 0 := by intro h; rw [h] at nd; norm_num at nd
    refine ⟨0,1,C/(2*B),by norm_num,?_⟩
    intro x y eq
    apply (eq_div_iff (by positivity : (2:ℝ)*B ≠ 0)).mpr
    linear_combination eq
  · let v := B + Real.sqrt (A^2+B^2)
    have vv : v^2 - A^2 = 2*B*v := by
      unfold v
      nlinarith [Real.sq_sqrt (show 0 ≤ A^2+B^2 by positivity)]
    refine ⟨A,v,v*C,by positivity,?_⟩
    intro x y eq
    linear_combination v*eq + x*y*vv

/-- In a nondegenerate chart either sign of K allows normalization by a similarity.
The antipodal exclusion gives the full image cardinality after squaring. -/
lemma scaled {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 10 ≤ S.card) (u v : ℝ² → ℝ) {D K : ℝ}
    (pos : 0 < D) (nk : K ≠ 0)
    (hyp : ∀ x ∈ S, u x * v x = K)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = D*dist x y^2)
    (apart : ∀ x ∈ S, ∀ y ∈ S, u x = -u y → v x = -v y → x = y) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,prod,ab⟩ : ∃ a b : ℝ, a*b = K ∧ a^2 = b^2 := by
    rcases lt_or_gt_of_ne nk with h|h
    · refine ⟨Real.sqrt (-K),-Real.sqrt (-K),?_,by ring⟩
      rw [mul_neg,← sq,Real.sq_sqrt (by linarith),neg_neg]
    · exact ⟨Real.sqrt K,Real.sqrt K,by rw [← sq,Real.sq_sqrt h.le],rfl⟩
  have na : a ≠ 0 := left_ne_zero_of_mul (prod.trans_ne nk)
  have nb : b ≠ 0 := right_ne_zero_of_mul (prod.trans_ne nk)
  refine HyperbolaEight.ten_image gp sx (fun x => u x/a) (fun x => v x/b)
    ?_ (A:=D/a^2) (by positivity) ?_ ?_
  · refine card.trans (ge_of_eq (card_image_of_injOn ?_))
    intro x hx y hy eq
    change (u x/a)^2 = (u y/a)^2 at eq
    have ux : u x ≠ 0 := left_ne_zero_of_mul ((hyp x hx).trans_ne nk)
    rw [div_pow, div_pow] at eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((div_left_inj' (pow_ne_zero 2 na)).mp eq) with h | h
    · have h' : v x = v y := by
        apply mul_left_cancel₀ ux
        rw [hyp x hx, h, hyp y hy]
      have e := iso x y
      rw [h, h', sub_self, sub_self] at e
      norm_num at e
      exact e.resolve_left pos.ne'
    · apply apart x hx y hy h
      apply mul_left_cancel₀ ux
      rw [hyp x hx, mul_neg, h, neg_mul, neg_neg, hyp y hy]
  · intro x hx
    rw [div_mul_div_comm,hyp x hx,prod,div_self nk]
  · intro x y
    rw [← sub_div,← sub_div, div_pow,div_pow,← ab,← add_div,iso]
    ring

set_option maxHeartbeats 1500000 in
theorem rectangular {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 10 ≤ S.card) (M : ℝ²) (A B C : ℝ)
    (nd : A^2+B^2 ≠ 0)
    (onCurve : ∀ p ∈ S, A*((4*p 0-M 0)^2-(4*p 1-M 1)^2)+B*(2*(4*p 0-M 0)*(4*p 1-M 1)) = C)
    (asym : ∀ p ∈ S, ∀ q ∈ S, 4*(p 0+q 0) = 2*M 0 → 4*(p 1+q 1) = 2*M 1 → p = q) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨u,v,K,pos,f⟩ := factor (C:=C) nd
  let U := fun p : ℝ² => u*(4*p 0-M 0)+v*(4*p 1-M 1)
  let V := fun p : ℝ² => v*(4*p 0-M 0)-u*(4*p 1-M 1)
  have hyp : ∀ x ∈ S, U x * V x = K := fun x hx => f _ _ (onCurve x hx)
  have nk : K ≠ 0 := by
    intro k0
    have lu := collinear_le_two gp.1
      (α:=4*u) (β:=4*v) (γ:=-(u*M 0+v*M 1)) (by nlinarith)
    have lv := collinear_le_two gp.1
      (α:=4*v) (β:=-(4*u)) (γ:=u*M 1-v*M 0) (by nlinarith)
    have sub : S ⊆ (X.filter (fun p => 4*u*p 0 + 4*v*p 1 + -(u*M 0+v*M 1) = 0)) ∪
        (X.filter (fun p => 4*v*p 0 + -(4*u)*p 1 + (u*M 1-v*M 0) = 0)) := by
      intro x hx
      rcases mul_eq_zero.mp ((hyp x hx).trans k0) with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨sx hx,by unfold U at g; linarith⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨sx hx,by unfold V at g; linarith⟩)
    have z := (card_le_card sub).trans (card_union_le _ _)
    omega
  refine scaled gp sx card U V (D:=16*(u^2+v^2)) (by positivity) nk hyp ?_ ?_
  · intro x y
    unfold U V
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
    ring
  · intro p hp q hq hU hV
    unfold U at hU
    unfold V at hV
    apply asym p hp q hq
    · apply mul_left_cancel₀ pos.ne'
      linear_combination u * hU + v * hV
    · apply mul_left_cancel₀ pos.ne'
      linear_combination v * hU - u * hV

end ConicSelection

/- An upper bound for the number of sites on each rectangular hyperbola. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace RadiusEnergy

theorem at_most_eighteen {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (bad : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y)
    (c : ℝ²) (A B C : ℝ) (nd : A ^ 2 + B ^ 2 ≠ 0) :
    (X.filter fun x => A * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
      2 * B * (x 0 - c 0) * (x 1 - c 1) = C).card ≤ 18 := by
  let H := X.filter fun x => A * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
      2 * B * (x 0 - c 0) * (x 1 - c 1) = C
  let M := (4 : ℝ) • c
  have small (p : ℝ² → Prop) [DecidablePred p]
      (hp : ∀ x y, p x → p y → x 0 + y 0 = 2 * c 0 → x 1 + y 1 = 2 * c 1 → x = y) :
      (H.filter p).card ≤ 9 := by
    by_contra h
    apply bad
    apply ConicSelection.rectangular (S := H.filter p) gp
      ((filter_subset p H).trans (filter_subset _ X)) (by omega) M A B (16*C) nd
    · intro x hx
      have f := (mem_filter.mp (mem_filter.mp hx).1).2
      change A*((4*x 0 - 4*c 0)^2-(4*x 1 - 4*c 1)^2)+B*(2*(4*x 0 - 4*c 0)*(4*x 1 - 4*c 1)) = 16*C
      linear_combination 16*f
    · intro x hx y hy e₀ e₁
      apply hp x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      · change 4*(x 0+y 0) = 2*(4*c 0) at e₀
        linarith
      · change 4*(x 1+y 1) = 2*(4*c 1) at e₁
        linarith
  let pos : ℝ² → Prop := fun x => c 0 < x 0 ∨ (x 0 = c 0 ∧ c 1 ≤ x 1)
  have a : (H.filter pos).card ≤ 9 := by
    apply small pos
    intro x y hx hy h0 h1
    rcases hx with h|⟨h,f⟩ <;> rcases hy with k|⟨k,g⟩ <;> try linarith
    ext i
    fin_cases i <;> simp <;> linarith
  have b : (H.filter fun x => ¬ pos x).card ≤ 9 := by
    apply small
    intro x y hx hy h0 h1
    have u : x 0 ≤ c 0 := not_lt.mp (fun q => hx (Or.inl q))
    have v : y 0 ≤ c 0 := not_lt.mp (fun q => hy (Or.inl q))
    have p : x 1 < c 1 := lt_of_not_ge (fun q => hx (Or.inr ⟨by linarith,q⟩))
    have q : y 1 < c 1 := lt_of_not_ge (fun q => hy (Or.inr ⟨by linarith,q⟩))
    linarith
  change H.card ≤ 18
  have both := card_filter_add_card_filter_not (s := H) pos
  omega

end RadiusEnergy

/- Incidence and pair bounds for fans with at most fourteen possible apices. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R2.lean#L933-L2384 (via LTS Wiki)
-- Reused code: counting, parallelogram, and fan cycle arguments from @bnb9001
-- (n_five_le.R1.H3.R3, n_five_le.R1.H3.R3.H1.R1, and n_five_le.R1.H3.R3.H2.R1.H2.R1), which
-- itself builds on @ivillar (#4882), @Genbox (#1550), Marcus Buffett (#4926), and @lettucrisp (#25886).
namespace OMA.DiskIncidences
open Finset EuclideanGeometry Erdos827 OMA.DenseMany
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R2.lean#L108-L115 (via LTS Wiki)
lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma reflected_dist (p q x : ℝ²) : dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1; abel

lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso; apply hab; ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]

lemma reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1; abel

lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e; subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma complex_sq_eq {u1 v1 u2 v2 : ℝ}
    (h1 : u1 ^ 2 - v1 ^ 2 = u2 ^ 2 - v2 ^ 2) (h2 : 2 * u1 * v1 = 2 * u2 * v2) :
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = -u2 ∧ v1 = -v2) := by
  have hsq_eq : (u1 ^ 2 + v1 ^ 2) ^ 2 = (u2 ^ 2 + v2 ^ 2) ^ 2 := by
    have e1 : (u1 ^ 2 - v1 ^ 2) ^ 2 + (2 * u1 * v1) ^ 2 = (u1 ^ 2 + v1 ^ 2) ^ 2 := by ring
    have e2 : (u2 ^ 2 - v2 ^ 2) ^ 2 + (2 * u2 * v2) ^ 2 = (u2 ^ 2 + v2 ^ 2) ^ 2 := by ring
    rw [← e1, ← e2, h1, h2]
  have hnorm : u1 ^ 2 + v1 ^ 2 = u2 ^ 2 + v2 ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
    · exact h
    · nlinarith
  have hu_sq : u1 ^ 2 = u2 ^ 2 := by linarith
  have hv_sq : v1 ^ 2 = v2 ^ 2 := by linarith
  have hprod : u1 * v1 = u2 * v2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with hu | hu <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq with hv | hv
  · exact Or.inl ⟨hu, hv⟩
  · by_cases hu0 : u2 = 0
    · rw [hu0] at hu; exact Or.inr ⟨by linarith, hv⟩
    · have hv0 : v2 = 0 := (mul_eq_zero.mp (by rw [hu, hv] at hprod; linarith)).resolve_left hu0
      rw [hv0] at hv; exact Or.inl ⟨hu, by linarith⟩
  · by_cases hv0 : v2 = 0
    · rw [hv0] at hv; exact Or.inr ⟨hu, by linarith⟩
    · have hu0 : u2 = 0 := (mul_eq_zero.mp (by rw [hu, hv] at hprod; linarith)).resolve_right hv0
      rw [hu0] at hu; exact Or.inl ⟨by linarith, hv⟩
  · exact Or.inr ⟨hu, hv⟩

lemma fan_core (a0 a1 p1 p2 p3 p4 q1 q2 q3 q4 r : ℝ)
    (h1 : (p1 - a0) ^ 2 + (q1 - a1) ^ 2 = r ^ 2)
    (h2 : (p2 - a0) ^ 2 + (q2 - a1) ^ 2 = r ^ 2)
    (h3 : (p3 - a0) ^ 2 + (q3 - a1) ^ 2 = r ^ 2)
    (h4 : (p4 - a0) ^ 2 + (q4 - a1) ^ 2 = r ^ 2) (M0 M1 : ℝ)
    (hM0 : M0 = (p1 + p2 - a0) + (p1 + p3 - a0) + (p3 + p4 - a0) + (p2 + p4 - a0))
    (hM1 : M1 = (q1 + q2 - a1) + (q1 + q3 - a1) + (q3 + q4 - a1) + (q2 + q4 - a1)) :
    (((4 * (p1 + p2 - a0) - M0) ^ 2 - (4 * (q1 + q2 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) *
      (2 * (4 * (p1 + p3 - a0) - M0) * (4 * (q1 + q3 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) -
    (2 * (4 * (p1 + p2 - a0) - M0) * (4 * (q1 + q2 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) *
      (((4 * (p1 + p3 - a0) - M0) ^ 2 - (4 * (q1 + q3 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) = 0 := by
  subst hM0 hM1
  linear_combination
    (-256 * (2*a0*q2 - 2*a0*q3 - 2*a1*p2 + 2*a1*p3 + p2*q3 + p2*q4 - p3*q2 - p3*q4
      - p4*q2 + p4*q3)) * h1
    + (-256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q3 + p1*q4 - p3*q1 + p3*q4
      - p4*q1 - p4*q3)) * h2
    + (256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q2 + p1*q4 - p2*q1 + p2*q4
      - p4*q1 - p4*q2)) * h3
    + (-256 * (-2*a0*q2 + 2*a0*q3 + 2*a1*p2 - 2*a1*p3 + p1*q2 - p1*q3 - p2*q1 - p2*q3
      + p3*q1 + p3*q2)) * h4

lemma apex_geom {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    let M := b₁ + b₂ + b₃ + b₄
    b₁ + b₃ = b₂ + b₄ ∧
    (((4 * b₁ 0 - M 0) ^ 2 - (4 * b₁ 1 - M 1) ^ 2) - ((4 * a 0 - M 0) ^ 2 - (4 * a 1 - M 1) ^ 2)) *
      (2 * (4 * b₂ 0 - M 0) * (4 * b₂ 1 - M 1) - 2 * (4 * a 0 - M 0) * (4 * a 1 - M 1)) -
    (2 * (4 * b₁ 0 - M 0) * (4 * b₁ 1 - M 1) - 2 * (4 * a 0 - M 0) * (4 * a 1 - M 1)) *
      (((4 * b₂ 0 - M 0) ^ 2 - (4 * b₂ 1 - M 1) ^ 2) - ((4 * a 0 - M 0) ^ 2 - (4 * a 1 - M 1) ^ 2)) = 0 := by
  intro M
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp)) (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp)) (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp)) (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp)) (k₄ b₃ (by simp))
  have hpara : b₁ + b₃ = b₂ + b₄ := by
    have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by rw [hb, hc, hd, he]; abel
    have k := congrArg (fun z => z - (a + a)) this
    have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
    have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
    change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
    rwa [l, m] at k
  refine ⟨hpara, ?_⟩
  have coord (x p q : ℝ²) (h : a + x = p + q) (i : Fin 2) : x i = p i + q i - a i := by
    have := congrArg (fun z : ℝ² => z i) h
    simp only [PiLp.add_apply] at this; linarith
  have hb0 := coord b₁ o₁ o₂ hb 0; have hb1 := coord b₁ o₁ o₂ hb 1
  have hc0 := coord b₂ o₁ o₃ hc 0; have hc1 := coord b₂ o₁ o₃ hc 1
  have he0 := coord b₃ o₃ o₄ he 0; have he1 := coord b₃ o₃ o₄ he 1
  have hd0 := coord b₄ o₂ o₄ hd 0; have hd1 := coord b₄ o₂ o₄ hd 1
  have sq (o : ℝ²) (h : dist a o = r) : (o 0 - a 0) ^ 2 + (o 1 - a 1) ^ 2 = r ^ 2 := by
    rw [← h, dist_comm, dist_sq]
  have hM0 : M 0 = (o₁ 0 + o₂ 0 - a 0) + (o₁ 0 + o₃ 0 - a 0) + (o₃ 0 + o₄ 0 - a 0) + (o₂ 0 + o₄ 0 - a 0) := by
    dsimp only [M]; simp only [PiLp.add_apply]; linarith
  have hM1 : M 1 = (o₁ 1 + o₂ 1 - a 1) + (o₁ 1 + o₃ 1 - a 1) + (o₃ 1 + o₄ 1 - a 1) + (o₂ 1 + o₄ 1 - a 1) := by
    dsimp only [M]; simp only [PiLp.add_apply]; linarith
  have K := fan_core (a 0) (a 1) (o₁ 0) (o₂ 0) (o₃ 0) (o₄ 0) (o₁ 1) (o₂ 1) (o₃ 1) (o₄ 1) r
    (sq o₁ (k₁ a (by simp))) (sq o₂ (k₂ a (by simp))) (sq o₃ (k₃ a (by simp))) (sq o₄ (k₄ a (by simp)))
    (M 0) (M 1) hM0 hM1
  rw [← hb0, ← hb1, ← hc0, ← hc1] at K
  exact K

lemma fan_le_M (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) :
    ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card := by
  obtain ⟨c, track, _⟩ := Erdos827RefinedGeo.radius_coloring X gp
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ4, a, ha, haQ, r, b₁, b₂, b₃, b₄, hQe, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
  have h1 : b₁ ∈ X := hQX (hQe ▸ by simp)
  have h2 : b₂ ∈ X := hQX (hQe ▸ by simp)
  have h3 : b₃ ∈ X := hQX (hQe ▸ by simp)
  have h4 : b₄ ∈ X := hQX (hQe ▸ by simp)
  have a1 : a ≠ b₁ := fun e => haQ (hQe ▸ e ▸ by simp)
  have a2 : a ≠ b₂ := fun e => haQ (hQe ▸ e ▸ by simp)
  have a3 : a ≠ b₃ := fun e => haQ (hQe ▸ e ▸ by simp)
  have a4 : a ≠ b₄ := fun e => haQ (hQe ▸ e ▸ by simp)
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ hQc)
  have hpara := (apex_geom gp.2 ha h1 h2 h3 h4 a1 a2 a3 a4 ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41).1
  refine mem_filter.mpr ⟨hQ4, ?_⟩
  let T1 : Finset ℝ² := {b₁, b₂, b₃}
  let T2 : Finset ℝ² := {b₃, b₄, b₁}
  let T3 : Finset ℝ² := {b₂, b₃, b₄}
  let T4 : Finset ℝ² := {b₄, b₁, b₂}
  have hT1c : T1.card = 3 := card_eq_three.mpr ⟨b₁, b₂, b₃, d12, d13, d23, rfl⟩
  have hT2c : T2.card = 3 := card_eq_three.mpr ⟨b₃, b₄, b₁, d34, d13.symm, d14.symm, rfl⟩
  have hT3c : T3.card = 3 := card_eq_three.mpr ⟨b₂, b₃, b₄, d23, d24, d34, rfl⟩
  have hT4c : T4.card = 3 := card_eq_three.mpr ⟨b₄, b₁, b₂, d14.symm, d24.symm, d12, rfl⟩
  have hT1Q : T1 ⊆ Q := by rw [hQe]; intro x hx; simp [T1] at hx ⊢; tauto
  have hT2Q : T2 ⊆ Q := by rw [hQe]; intro x hx; simp [T2] at hx ⊢; tauto
  have hT3Q : T3 ⊆ Q := by rw [hQe]; intro x hx; simp [T3] at hx ⊢; tauto
  have hT4Q : T4 ⊆ Q := by rw [hQe]; intro x hx; simp [T4] at hx ⊢; tauto
  have r12 : ∃ s, OnCircleOfRadius T1 s ∧ OnCircleOfRadius T2 s := by
    refine ⟨c T1, (track T1 (hT1Q.trans hQX) hT1c (c T1)).mp rfl,
      reflect_circle b₁ b₃ (fun y hy => ?_) (c T1) ((track T1 (hT1Q.trans hQX) hT1c (c T1)).mp rfl)⟩
    simp only [T1, T2, mem_insert, mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (by abel)
    · exact Or.inr (Or.inl (by rw [hpara]; abel))
    · exact Or.inr (Or.inr (by abel))
  have r34 : ∃ s, OnCircleOfRadius T3 s ∧ OnCircleOfRadius T4 s := by
    refine ⟨c T3, (track T3 (hT3Q.trans hQX) hT3c (c T3)).mp rfl,
      reflect_circle b₁ b₃ (fun y hy => ?_) (c T3) ((track T3 (hT3Q.trans hQX) hT3c (c T3)).mp rfl)⟩
    simp only [T3, T4, mem_insert, mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (by rw [hpara]; abel)
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (by rw [hpara]; abel))
  have n12 : T1 ≠ T2 := fun e => by
    have : b₂ ∈ T2 := e ▸ (by simp [T1] : b₂ ∈ T1)
    simp [T2, d12.symm, d23, d24] at this
  have n34 : T3 ≠ T4 := fun e => by
    have : b₃ ∈ T4 := e ▸ (by simp [T3] : b₃ ∈ T3)
    simp [T4, d13.symm, d23.symm, d34] at this
  have n13 : T1 ≠ T3 := fun e => by
    have : b₁ ∈ T3 := e ▸ (by simp [T1] : b₁ ∈ T1)
    simp [T3, d12, d13, d14] at this
  have n14 : T1 ≠ T4 := fun e => by
    have : b₃ ∈ T4 := e ▸ (by simp [T1] : b₃ ∈ T1)
    simp [T4, d13.symm, d23.symm, d34] at this
  have n23 : T2 ≠ T3 := fun e => by
    have : b₁ ∈ T3 := e ▸ (by simp [T2] : b₁ ∈ T2)
    simp [T3, d12, d13, d14] at this
  have n24 : T2 ≠ T4 := fun e => by
    have : b₃ ∈ T4 := e ▸ (by simp [T2] : b₃ ∈ T2)
    simp [T4, d13.symm, d23.symm, d34] at this
  have sub : ({(T1, T2), (T2, T1), (T3, T4), (T4, T3)} : Finset (Finset ℝ² × Finset ℝ²)) ⊆
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT1Q, hT1c⟩,
        mem_powersetCard.mpr ⟨hT2Q, hT2c⟩⟩, n12.symm, r12⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT2Q, hT2c⟩,
        mem_powersetCard.mpr ⟨hT1Q, hT1c⟩⟩, n12, let ⟨s, hs1, hs2⟩ := r12; ⟨s, hs2, hs1⟩⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT3Q, hT3c⟩,
        mem_powersetCard.mpr ⟨hT4Q, hT4c⟩⟩, n34.symm, r34⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT4Q, hT4c⟩,
        mem_powersetCard.mpr ⟨hT3Q, hT3c⟩⟩, n34, let ⟨s, hs1, hs2⟩ := r34; ⟨s, hs2, hs1⟩⟩
  have c4 : ({(T1, T2), (T2, T1), (T3, T4), (T4, T3)} : Finset (Finset ℝ² × Finset ℝ²)).card = 4 := by
    rw [card_insert_of_notMem (by simp [n12, n13, n14]),
      card_insert_of_notMem (by simp [n23, n24]),
      card_pair (fun e => n34 (Prod.mk.inj e).1)]
  rw [← c4]
  exact card_le_card sub

lemma fan_incidences_le_14P (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (hhyp : ∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
      (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ 18) :
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    14 * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card := by
  let isFan (a : ℝ²) (Q : Finset ℝ²) : Prop :=
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r
  let Pset := (X.powersetCard 4).filter fun Q => ∃ a ∈ X, a ∉ Q ∧ isFan a Q
  have hlhs : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (isFan a)).card) =
      ∑ Q ∈ Pset, (X.filter fun a => a ∉ Q ∧ isFan a Q).card := by
    have step' (a : ℝ²) (ha : a ∈ X) : (((X.erase a).powersetCard 4).filter (isFan a)).card =
        (Pset.filter fun Q => a ∉ Q ∧ isFan a Q).card := by
      congr 1; ext Q
      simp only [mem_filter, mem_powersetCard, Pset]
      constructor
      · rintro ⟨⟨hsub, h4⟩, hf⟩
        have haQ : a ∉ Q := fun h => notMem_erase a X (hsub h)
        have hQX : Q ⊆ X := hsub.trans (erase_subset a X)
        exact ⟨⟨⟨hQX, h4⟩, ⟨a, ha, haQ, hf⟩⟩, haQ, hf⟩
      · rintro ⟨⟨⟨hQX, h4⟩, _⟩, haQ, hf⟩
        exact ⟨⟨fun x hx => mem_erase.mpr ⟨fun e => haQ (e ▸ hx), hQX hx⟩, h4⟩, hf⟩
    rw [sum_congr rfl step', exchange X Pset (fun a Q => a ∉ Q ∧ isFan a Q)]
  rw [hlhs]
  calc ∑ Q ∈ Pset, (X.filter fun a => a ∉ Q ∧ isFan a Q).card
      ≤ ∑ _Q ∈ Pset, 14 := sum_le_sum fun Q hQ => ?_
    _ = 14 * Pset.card := by rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨hQ4, a₀, ha₀X, ha₀Q, r₀, b₁, b₂, b₃, b₄, hQe, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ hQc)
  have hb₁ : b₁ ∈ X := hQX (hQe ▸ by simp)
  have hb₂ : b₂ ∈ X := hQX (hQe ▸ by simp)
  have hb₃ : b₃ ∈ X := hQX (hQe ▸ by simp)
  have hb₄ : b₄ ∈ X := hQX (hQe ▸ by simp)
  have ha01 : a₀ ≠ b₁ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha02 : a₀ ≠ b₂ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha03 : a₀ ≠ b₃ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha04 : a₀ ≠ b₄ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have hpara0 := (apex_geom gp.2 ha₀X hb₁ hb₂ hb₃ hb₄ ha01 ha02 ha03 ha04
    ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41).1
  let M : ℝ² := b₁ + b₂ + b₃ + b₄
  let c : ℝ² := (1 / 4 : ℝ) • M
  have hc0 : c 0 = M 0 / 4 := by simp [c]; ring
  have hc1 : c 1 = M 1 / 4 := by simp [c]; ring
  let sx (x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
  let sy (x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
  let α : ℝ := sy b₂ - sy b₁
  let β : ℝ := -(sx b₂ - sx b₁)
  let γ : ℝ := α * ((b₁ 0 - c 0) ^ 2 - (b₁ 1 - c 1) ^ 2) + 2 * β * (b₁ 0 - c 0) * (b₁ 1 - c 1)
  have hab : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα : α = 0 := by nlinarith only [h0]
    have hβ : β = 0 := by nlinarith only [h0]
    have hsx : sx b₁ = sx b₂ := by dsimp only [β] at hβ; linarith only [hβ]
    have hsy : sy b₁ = sy b₂ := by dsimp only [α] at hα; linarith only [hα]
    rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact d12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
    · have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
      have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
      simp only [PiLp.add_apply] at hp0 hp1
      have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
      have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
      exact d23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
  let H := X.filter fun x =>
    α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ
  have hH_iff (x : ℝ²) :
      (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ) ↔
      ((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x) = 0) := by
    have heq : 16 * (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) - γ) =
        -((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x)) := by
      dsimp only [α, β, γ, sx, sy]
      rw [hc0, hc1]; ring
    constructor <;> intro h <;> linarith only [heq, h]
  have hsq13 : sx b₃ = sx b₁ ∧ sy b₃ = sy b₁ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₃ 0 - M 0 = -(4 * b₁ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₃ 1 - M 1 = -(4 * b₁ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hsq24 : sx b₄ = sx b₂ ∧ sy b₄ = sy b₂ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₄ 0 - M 0 = -(4 * b₂ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₄ 1 - M 1 = -(4 * b₂ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hQH : Q ⊆ H := by
    intro x hx
    refine mem_filter.mpr ⟨hQX hx, (hH_iff x).mpr ?_⟩
    rw [hQe] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · ring
    · ring
    · rw [hsq13.1, hsq13.2]; ring
    · rw [hsq24.1, hsq24.2]; ring
  have hAH : (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := by
    intro a ha
    obtain ⟨haX, haQ, r, c₁, c₂, c₃, c₄, hQce, k12, k23, k34, k41⟩ := mem_filter.mp ha
    obtain ⟨e12, e13, e14, e23, e24, e34⟩ := distinct4 (hQce ▸ hQc)
    have hc1' : c₁ ∈ X := hQX (hQce ▸ by simp)
    have hc2' : c₂ ∈ X := hQX (hQce ▸ by simp)
    have hc3' : c₃ ∈ X := hQX (hQce ▸ by simp)
    have hc4' : c₄ ∈ X := hQX (hQce ▸ by simp)
    have ac1 : a ≠ c₁ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac2 : a ≠ c₂ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac3 : a ≠ c₃ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac4 : a ≠ c₄ := fun e => haQ (hQce ▸ e ▸ by simp)
    have hgeom := apex_geom gp.2 haX hc1' hc2' hc3' hc4' ac1 ac2 ac3 ac4
      ⟨e12, e13, e14, e23, e24, e34⟩ k12 k23 k34 k41
    have hMeq : c₁ + c₂ + c₃ + c₄ = M := by
      have hsumQ (x₁ x₂ x₃ x₄ : ℝ²) (h : Q = {x₁, x₂, x₃, x₄})
          (hd : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄) :
          ∑ x ∈ Q, x = x₁ + x₂ + x₃ + x₄ := by
        rw [h, sum_insert (by simp [hd.1, hd.2.1, hd.2.2.1]),
          sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
          sum_pair hd.2.2.2.2.2]; abel
      rw [← hsumQ c₁ c₂ c₃ c₄ hQce ⟨e12, e13, e14, e23, e24, e34⟩,
        hsumQ b₁ b₂ b₃ b₄ hQe ⟨d12, d13, d14, d23, d24, d34⟩]
    have hcol_c : (sx c₁ - sx a) * (sy c₂ - sy a) - (sy c₁ - sy a) * (sx c₂ - sx a) = 0 := by
      dsimp only [sx, sy]; rw [← hMeq]; exact hgeom.2
    have hsq_mem (x : ℝ²) (hx : x ∈ Q) :
        (sx x = sx b₁ ∧ sy x = sy b₁) ∨ (sx x = sx b₂ ∧ sy x = sy b₂) := by
      rw [hQe] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hsq13
      · exact Or.inr hsq24
    have hne_sq : ¬ (sx c₁ = sx c₂ ∧ sy c₁ = sy c₂) := by
      rintro ⟨hsx, hsy⟩
      rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact e12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
      · have hp0 := congrArg (fun z : ℝ² => z 0) hgeom.1
        have hp1 := congrArg (fun z : ℝ² => z 1) hgeom.1
        simp only [PiLp.add_apply] at hp0 hp1
        have hM0 : M 0 = c₁ 0 + c₂ 0 + c₃ 0 + c₄ 0 := by rw [← hMeq]; simp only [PiLp.add_apply]
        have hM1 : M 1 = c₁ 1 + c₂ 1 + c₃ 1 + c₄ 1 := by rw [← hMeq]; simp only [PiLp.add_apply]
        exact e23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
    refine mem_filter.mpr ⟨haX, (hH_iff a).mpr ?_⟩
    rcases hsq_mem c₁ (hQce ▸ by simp) with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;>
      rcases hsq_mem c₂ (hQce ▸ by simp) with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
    · rw [h1x, h1y, h2x, h2y] at hcol_c; exact hcol_c
    · rw [h1x, h1y, h2x, h2y] at hcol_c; linarith only [hcol_c]
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
  have hdisj : Disjoint Q (X.filter fun a => a ∉ Q ∧ isFan a Q) := by
    rw [disjoint_left]
    intro x hxQ hxF
    exact (mem_filter.mp hxF).2.1 hxQ
  have hunion : Q ∪ (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := union_subset hQH hAH
  have hcard_le := card_le_card hunion
  rw [card_union_of_disjoint hdisj, hQc] at hcard_le
  have hH18 := hhyp c α β γ hab
  change H.card ≤ 18 at hH18
  omega

lemma nat_mk_bound1 {m a : ℕ} (hma : 4 * m ≤ 72 + a) (ham : a ≤ 2 * m) :
    m * (m - 1) ≤ 17 * m + 9 * a := by
  have hm : m ≤ 36 := by omega
  by_cases h : m ≤ 18
  · have : m * (m - 1) ≤ 17 * m := by
      cases m with
      | zero => simp
      | succ k =>
        have : k ≤ 17 := by omega
        calc (k + 1) * k = k * (k + 1) := mul_comm _ _
          _ ≤ 17 * (k + 1) := Nat.mul_le_mul_right _ this
    omega
  · have h1 : m * (m - 1) = 17 * m + m * (m - 18) := by
      have : m - 1 = 17 + (m - 18) := by omega
      rw [this, mul_add, mul_comm m 17]
    have h2 : m * (m - 18) ≤ 36 * (m - 18) := Nat.mul_le_mul_right _ hm
    have h3 : 4 * (m - 18) ≤ a := by omega
    have h4 : 36 * (m - 18) = 9 * (4 * (m - 18)) := by ring
    have h5 : 9 * (4 * (m - 18)) ≤ 9 * a := Nat.mul_le_mul_left 9 h3
    omega

lemma nat_mk_bound2 {m a : ℕ} (hma : 4 * m ≤ 72 + a) (ham : a ≤ 2 * m) :
    m * (m - 1) ≤ a + 2 * (a - m) + 17 * m + 7 * a := by
  have hm : m ≤ 36 := by omega
  by_cases hle : a ≤ m
  · have hm24 : m ≤ 24 := by omega
    have h0 : a - m = 0 := by omega
    rw [h0]
    by_cases h18 : m ≤ 18
    · have : m * (m - 1) ≤ 17 * m := by
        cases m with
        | zero => simp
        | succ k =>
          have : k ≤ 17 := by omega
          calc (k + 1) * k = k * (k + 1) := mul_comm _ _
            _ ≤ 17 * (k + 1) := Nat.mul_le_mul_right _ this
      omega
    · have h1 : m * (m - 1) = 17 * m + m * (m - 18) := by
        have : m - 1 = 17 + (m - 18) := by omega
        rw [this, mul_add, mul_comm m 17]
      have h2 : m * (m - 18) ≤ 24 * (m - 18) := Nat.mul_le_mul_right _ hm24
      have h3 : 4 * (m - 18) ≤ a := by omega
      have h4 : 24 * (m - 18) = 6 * (4 * (m - 18)) := by ring
      have h5 : 6 * (4 * (m - 18)) ≤ 6 * a := Nat.mul_le_mul_left 6 h3
      omega
  · have hsub : 2 * (a - m) + 2 * m = 2 * a := by omega
    by_cases h16 : m ≤ 16
    · have : m * (m - 1) ≤ 15 * m := by
        cases m with
        | zero => simp
        | succ k =>
          have : k ≤ 15 := by omega
          calc (k + 1) * k = k * (k + 1) := mul_comm _ _
            _ ≤ 15 * (k + 1) := Nat.mul_le_mul_right _ this
      omega
    · by_cases h26 : m ≤ 26
      · have h1 : m * (m - 1) + 2 * m = 17 * m + m * (m - 16) := by
          have : m - 1 + 2 = 17 + (m - 16) := by omega
          calc m * (m - 1) + 2 * m = m * (m - 1 + 2) := by ring
            _ = m * (17 + (m - 16)) := by rw [this]
            _ = 17 * m + m * (m - 16) := by ring
        have h2 : m * (m - 16) ≤ m * 10 := Nat.mul_le_mul_left m (by omega)
        omega
      · have h1 : m * (m - 1) + 2 * m = 17 * m + m * (m - 16) := by
          have : m - 1 + 2 = 17 + (m - 16) := by omega
          calc m * (m - 1) + 2 * m = m * (m - 1 + 2) := by ring
            _ = m * (17 + (m - 16)) := by rw [this]
            _ = 17 * m + m * (m - 16) := by ring
        have h2 : m * (m - 16) + 720 ≤ 40 * m := by
          interval_cases m <;> decide
        omega

lemma shadow_naive {α : Type*} [DecidableEq α] (X : Finset α) (D : Finset (Finset α))
    (hX : X.card = 37) (hd : D ⊆ X.powersetCard 4) :
    ((X.powersetCard 5).filter fun Y => ∃ d ∈ D, d ⊆ Y).card ≤ 33 * D.card := by
  let Z := X.powersetCard 5
  have kz : (∑ Y ∈ Z, (D.filter (· ⊆ Y)).card) = 33 * D.card := by
    rw [exchange Z D (fun Y d => d ⊆ Y)]
    have one (d) (h : d ∈ D) : (Z.filter (d ⊆ ·)).card = 33 := by
      obtain ⟨s, sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega), sz, hX]; decide
    simpa [mul_comm] using sum_congr rfl one
  rw [← kz, card_filter]
  apply sum_le_sum
  intro Y _
  by_cases h : ∃ d ∈ D, d ⊆ Y
  · simp only [h, ite_true]
    exact card_pos.mpr (filter_nonempty_iff.mpr h)
  · simp [h]

lemma class_le_four {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) (r : ℝ) :
    ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card ≤ 4 := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have dbl := exchange Q ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)) (fun u e => u ∈ e)
  have rhs : ∀ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r),
      (Q.filter (fun u => u ∈ e)).card = 2 := by
    intro e he
    obtain ⟨eQ, e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have : Q.filter (fun u => u ∈ e) = e := by
      ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨eQ h, h⟩⟩
    rw [this, e2]
  have lhs : ∀ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 2 := by
    intro u hu
    have uX : u ∈ X := erase_subset a X (QX hu)
    have au : a ≠ u := fun h => by rw [← h] at hu; exact notMem_erase a X (QX hu)
    have B2 : ({a, u} : Finset α).card = 2 := card_pair au
    have BX : ({a, u} : Finset α) ⊆ X := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [mem_singleton.mp hx]; exact uX
    have fib := edge_fiber X {a, u} c r B2 (edges _ BX B2 r)
    refine le_trans (card_le_card_of_injOn (fun e => insert a e) ?_ ?_) fib
    · intro e he
      obtain ⟨he, ue⟩ := mem_filter.mp he
      obtain ⟨he, col⟩ := mem_filter.mp he
      obtain ⟨eQ, e2⟩ := mem_powersetCard.mp he
      have ae : a ∉ e := fun h => notMem_erase a X (QX (eQ h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, col⟩
      · exact insert_subset ha (eQ.trans (QX.trans (erase_subset a X)))
      · rw [card_insert_of_notMem ae, e2]
      · intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact mem_insert_of_mem ue
    · intro e he e' he' h
      have ae : a ∉ e := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).1 k))
      have ae' : a ∉ e' := fun k => notMem_erase a X
        (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).1 k))
      have h' : insert a e = insert a e' := h
      rw [← erase_insert ae, h', erase_insert ae']
  have := sum_le_sum lhs
  rw [dbl, sum_congr rfl rhs, sum_const, smul_eq_mul, sum_const, smul_eq_mul, Q4] at this
  omega

lemma big_le_four {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)).card ≤ 4 := by
  have Q4 := (mem_powersetCard.mp hQ).2
  by_cases h : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) = ∅
  · rw [h, card_empty]; omega
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨-, h4₀⟩ := mem_filter.mp he₀
  have sub : ((Q.powersetCard 2).filter (fun e => 4 ≤ ((Q.powersetCard 2).filter
      (fun e' => c (insert a e') = c (insert a e))).card)) ⊆
      (Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)) := by
    intro e he
    obtain ⟨heQ, h4⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨heQ, ?_⟩
    by_contra hne
    have empty : ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∩
        ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) = ∅ := by
      ext x; simp only [mem_inter, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩; exact hne (h1.symm.trans h2)
    have u := card_union_add_card_inter
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e)))
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀)))
    rw [empty, card_empty] at u
    have le := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))) ∪
      ((Q.powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e₀))) ⊆ Q.powersetCard 2)
    rw [card_powersetCard, Q4] at le
    have : Nat.choose 4 2 = 6 := by decide
    omega
  exact (card_le_card sub).trans (class_le_four X c edges ha hQ _)

lemma recover {α : Type*} [DecidableEq α] {w q : Finset α} {a : α} (wq : w ∩ q = {a}) (aq : a ∈ q) :
    q = insert a (((w ∪ q).erase a) \ w) := by
  ext z; simp only [mem_insert, mem_sdiff, mem_erase, mem_union]
  constructor
  · intro hz
    by_cases za : z = a
    · exact Or.inl za
    · refine Or.inr ⟨⟨za, Or.inr hz⟩, fun zw => za ?_⟩
      have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, hz⟩
      rw [wq] at this; exact mem_singleton.mp this
  · rintro (rfl | ⟨⟨-, zw | zq⟩, nw⟩)
    · exact aq
    · exact absurd zw nw
    · exact zq

lemma no_three_tri {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a u : α} (ua : u ≠ a) {t₁ t₂ t₃ : Finset α} (h1 : t₁ ∈ X.powersetCard 3)
    (h2 : t₂ ∈ X.powersetCard 3) (h3 : t₃ ∈ X.powersetCard 3)
    (a1 : a ∈ t₁) (u1 : u ∈ t₁) (a2 : a ∈ t₂) (u2 : u ∈ t₂) (a3 : a ∈ t₃) (u3 : u ∈ t₃)
    (c2 : c t₂ = c t₁) (c3 : c t₃ = c t₁) (n12 : t₁ ≠ t₂) (n13 : t₁ ≠ t₃) (n23 : t₂ ≠ t₃) :
    False := by
  have B2 : ({a, u} : Finset α).card = 2 := card_pair (Ne.symm ua)
  have psub (t : Finset α) (at_ : a ∈ t) (ut : u ∈ t) : ({a, u} : Finset α) ⊆ t := by
    intro z hz; rcases mem_insert.mp hz with rfl | hz
    · exact at_
    · rw [mem_singleton.mp hz]; exact ut
  have BX : ({a, u} : Finset α) ⊆ X := (psub t₁ a1 u1).trans (mem_powersetCard.mp h1).1
  have fib := edge_fiber X {a, u} c (c t₁) B2 (edges _ BX B2 _)
  have sub : ({t₁, t₂, t₃} : Finset (Finset α)) ⊆
      ((X.powersetCard 3).filter (({a, u} : Finset α) ⊆ ·)).filter (fun T => c T = c t₁) := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, psub _ a1 u1⟩, rfl⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h2, psub _ a2 u2⟩, c2⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3, psub _ a3 u3⟩, c3⟩
  have := card_le_card sub
  rw [card_eq_three.mpr ⟨_, _, _, n12, n13, n23, rfl⟩] at this
  omega

lemma two_middles {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} {w q h h' : Finset α}
    (w3 : w ∈ X.powersetCard 3) (q3 : q ∈ X.powersetCard 3) (h3 : h ∈ X.powersetCard 3)
    (h3' : h' ∈ X.powersetCard 3)
    (hw : a ∈ h ∧ a ∈ w ∧ h ≠ w ∧ c h = c w ∧ (h ∩ w).card = 2)
    (hq : a ∈ h ∧ a ∈ q ∧ h ≠ q ∧ c h = c q ∧ (h ∩ q).card = 2)
    (hw' : a ∈ h' ∧ a ∈ w ∧ h' ≠ w ∧ c h' = c w ∧ (h' ∩ w).card = 2)
    (hq' : a ∈ h' ∧ a ∈ q ∧ h' ≠ q ∧ c h' = c q ∧ (h' ∩ q).card = 2)
    (wq : w ≠ q) (iwq : (w ∩ q).card ≠ 2) (hh : h ≠ h') :
    w ∩ q = {a} ∧ (w ∪ q).erase a ∈ (X.erase a).powersetCard 4 ∧
    (∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, (w ∪ q).erase a = {b₁, b₂, b₃, b₄} ∧
      c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧ c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) ∧
    w.erase a ∈ ((((w ∪ q).erase a).powersetCard 2).filter (fun e => 4 ≤
      ((((w ∪ q).erase a).powersetCard 2).filter
        (fun e' => c (insert a e') = c (insert a e))).card)) := by
  obtain ⟨wX, wc⟩ := mem_powersetCard.mp w3
  obtain ⟨qX, qc⟩ := mem_powersetCard.mp q3
  obtain ⟨-, hc⟩ := mem_powersetCard.mp h3
  obtain ⟨-, hc'⟩ := mem_powersetCard.mp h3'
  have aw := hw.2.1; have aq := hq.2.1; have ah := hw.1; have ah' := hw'.1
  have wq1 : w ∩ q = {a} := by
    have le : (w ∩ q).card ≤ 3 := wc ▸ card_le_card inter_subset_left
    have ne3 : (w ∩ q).card ≠ 3 := fun k =>
      wq ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have pos : a ∈ w ∩ q := mem_inter.mpr ⟨aw, aq⟩
    have c1 : (w ∩ q).card = 1 := by have := card_pos.mpr ⟨a, pos⟩; omega
    obtain ⟨z, hz⟩ := card_eq_one.mp c1
    rw [hz] at pos ⊢; rw [mem_singleton.mp pos]
  have only (z : α) (zw : z ∈ w) (zq : z ∈ q) : z = a := by
    have : z ∈ w ∩ q := mem_inter.mpr ⟨zw, zq⟩
    rw [wq1] at this; exact mem_singleton.mp this
  have sub_union (t : Finset α) (tc : t.card = 3) (tw : (t ∩ w).card = 2)
      (tq : (t ∩ q).card = 2) : t ⊆ w ∪ q := by
    have i1 : (t ∩ w) ∩ (t ∩ q) ⊆ w ∩ q := fun z hz => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp (mem_inter.mp hz).2).2⟩
    have i2 := card_le_card i1
    rw [wq1, card_singleton] at i2
    have uu := card_union_add_card_inter (t ∩ w) (t ∩ q)
    have e : (t ∩ w) ∪ (t ∩ q) = t :=
      eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
    intro z hz; rw [← e] at hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ (mem_inter.mp hz).2
    · exact mem_union_right _ (mem_inter.mp hz).2
  have hs := sub_union h hc hw.2.2.2.2 hq.2.2.2.2
  have hs' := sub_union h' hc' hw'.2.2.2.2 hq'.2.2.2.2
  have hh1 : ∀ u ∈ h, u ∈ h' → u = a := by
    intro u uh uh'; by_contra ua
    rcases mem_union.mp (hs uh) with uw | uq
    · exact no_three_tri X c edges ua w3 h3 h3' aw uw ah uh ah' uh' hw.2.2.2.1 hw'.2.2.2.1
        hw.2.2.1.symm hw'.2.2.1.symm hh
    · exact no_three_tri X c edges ua q3 h3 h3' aq uq ah uh ah' uh' hq.2.2.2.1 hq'.2.2.2.1
        hq.2.2.1.symm hq'.2.2.1.symm hh
  have one (s : Finset α) (hs2 : s.card = 2) (as : a ∈ s) : ∃ b, s.erase a = {b} :=
    card_eq_one.mp (by rw [card_erase_of_mem as, hs2])
  obtain ⟨b, hb⟩ := one (h ∩ w) hw.2.2.2.2 (mem_inter.mpr ⟨ah, aw⟩)
  obtain ⟨k, hk⟩ := one (h ∩ q) hq.2.2.2.2 (mem_inter.mpr ⟨ah, aq⟩)
  obtain ⟨ba, bhw⟩ := mem_erase.mp (by rw [hb]; exact mem_singleton_self b : b ∈ (h ∩ w).erase a)
  obtain ⟨bh, bw⟩ := mem_inter.mp bhw
  obtain ⟨ka, khq⟩ := mem_erase.mp (by rw [hk]; exact mem_singleton_self k : k ∈ (h ∩ q).erase a)
  obtain ⟨kh, kq⟩ := mem_inter.mp khq
  have two (s : Finset α) (hs3 : s.card = 3) (as : a ∈ s) (v : α) (vs : v ∈ s) (va : v ≠ a) :
      ∃ x, (s.erase a).erase v = {x} :=
    card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨va, vs⟩), card_erase_of_mem as, hs3])
  obtain ⟨x, hx⟩ := two w wc aw b bw ba
  obtain ⟨y, hy⟩ := two q qc aq k kq ka
  obtain ⟨xb, xwa⟩ := mem_erase.mp (by rw [hx]; exact mem_singleton_self x : x ∈ (w.erase a).erase b)
  obtain ⟨xa, xw⟩ := mem_erase.mp xwa
  obtain ⟨yk, yqa⟩ := mem_erase.mp (by rw [hy]; exact mem_singleton_self y : y ∈ (q.erase a).erase k)
  obtain ⟨ya, yq⟩ := mem_erase.mp yqa
  have bk : b ≠ k := fun e => ba (only b bw (e ▸ kq))
  have xk : x ≠ k := fun e => xa (only x xw (e ▸ kq))
  have xy : x ≠ y := fun e => xa (only x xw (e ▸ yq))
  have by' : b ≠ y := fun e => ba (only b bw (e ▸ yq))
  have tri3 (s : Finset α) (sc : s.card = 3) (p₁ p₂ p₃ : α) (m1 : p₁ ∈ s) (m2 : p₂ ∈ s)
      (m3 : p₃ ∈ s) (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n23 : p₂ ≠ p₃) : s = {p₁, p₂, p₃} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [sc, card_eq_three.mpr ⟨p₁, p₂, p₃, n12, n13, n23, rfl⟩]
  have wE : w = {a, x, b} := tri3 w wc a x b aw xw bw (Ne.symm xa) (Ne.symm ba) xb
  have hE : h = {a, b, k} := tri3 h hc a b k ah bh kh (Ne.symm ba) (Ne.symm ka) bk
  have qE : q = {a, k, y} := tri3 q qc a k y aq kq yq (Ne.symm ka) (Ne.symm ya) (Ne.symm yk)
  have avoid (z : α) (hz : z ∈ h') : z = a ∨ z = x ∨ z = y := by
    have zb : z ≠ b := fun e => ba (hh1 b bh (e ▸ hz))
    have zk : z ≠ k := fun e => ka (hh1 k kh (e ▸ hz))
    rcases mem_union.mp (hs' hz) with zw | zq
    · rw [wE] at zw; simp only [mem_insert, mem_singleton] at zw
      rcases zw with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e zb
    · rw [qE] at zq; simp only [mem_insert, mem_singleton] at zq
      rcases zq with e | e | e
      · exact Or.inl e
      · exact absurd e zk
      · exact Or.inr (Or.inr e)
  have hE' : h' = {a, y, x} := by
    apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton]
      rcases avoid z hz with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
    · rw [hc']; exact card_le_three
  have QE : (w ∪ q).erase a = {x, b, k, y} := by
    rw [wE, qE]; ext z; simp only [mem_erase, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨za, (e | e | e) | (e | e | e)⟩
      · exact absurd e za
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e za
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · rintro (e | e | e | e)
      · exact ⟨e ▸ xa, Or.inl (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ba, Or.inl (Or.inr (Or.inr e))⟩
      · exact ⟨e ▸ ka, Or.inr (Or.inr (Or.inl e))⟩
      · exact ⟨e ▸ ya, Or.inr (Or.inr (Or.inr e))⟩
  have Q4 : ((w ∪ q).erase a).card = 4 := by
    rw [QE, card_insert_of_notMem (by simp [xb, xk, xy]),
      card_insert_of_notMem (by simp [bk, by']), card_pair yk.symm]
  have cwq : c q = c w := hq.2.2.2.1.symm.trans hw.2.2.2.1
  refine ⟨wq1, mem_powersetCard.mpr ⟨erase_subset_erase a (union_subset wX qX), Q4⟩, ?_, ?_⟩
  · refine ⟨c w, x, b, k, y, QE, ?_, ?_, ?_, ?_⟩
    · rw [← wE]
    · rw [← hE]; exact hw.2.2.2.1
    · rw [← qE]; exact cwq
    · rw [← hE']; exact hw'.2.2.2.1
  · have ew : (w.erase a).card = 2 := by rw [card_erase_of_mem aw, wc]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a subset_union_left, ew⟩, ?_⟩
    have c4 : ({w, h, q, h'} : Finset (Finset α)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hw.2.2.1.symm, wq, hw'.2.2.1.symm]),
        card_insert_of_notMem (by simp [hq.2.2.1, hh]), card_pair hq'.2.2.1.symm]
    have facts : ∀ t ∈ ({w, h, q, h'} : Finset (Finset α)), a ∈ t ∧ t ⊆ w ∪ q ∧ t.card = 3 ∧
        c t = c w := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨aw, subset_union_left, wc, rfl⟩
      · exact ⟨ah, hs, hc, hw.2.2.2.1⟩
      · exact ⟨aq, subset_union_right, qc, cwq⟩
      · exact ⟨ah', hs', hc', hw'.2.2.2.1⟩
    rw [← c4]
    apply card_le_card_of_injOn (fun t => t.erase a)
    · intro t ht
      obtain ⟨at_, ts, tc, ct⟩ := facts t ht
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase a ts, ?_⟩, ?_⟩
      · rw [card_erase_of_mem at_, tc]
      · change c (insert a (t.erase a)) = c (insert a (w.erase a))
        rw [insert_erase at_, insert_erase aw, ct]
    · intro t ht t' ht' e
      have e' : t.erase a = t'.erase a := e
      rw [← insert_erase (facts t ht).1, e', insert_erase (facts t' ht').1]

/-- Combined refined vertex budget giving ALL THREE inequalities simultaneously:
(1) `2 E_a + 3 A_a ≤ S_a + 1260 + 2 tri_a + 4 I_a` (original `vb4`),
(2) `2 E_a ≤ 10710 + 8 A_a` (from `S_a ≤ 10710 + 9 A_a`),
(3) `2 E_a ≤ 10710 + 7 A_a + 2 tri_a + 4 I_a` (from `f(m,k) ≤ 17m + 14k`). -/
lemma vertex_bound_all {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    let G := (X.powersetCard 3).filter (a ∈ ·)
    let Aa := ∑ g ∈ G, (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card
    let Sa := ∑ g ∈ G, ((G.filter (fun q => c q = c g)).card - 1)
    let tria := (G.filter (fun g => 2 ≤ (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
      ¬ (∃ w₁ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         ∃ w₂ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
    let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    2 * Ea.card + 3 * Aa ≤ Sa + 1260 + 2 * tria + 4 * Ia ∧
    2 * Ea.card ≤ 10710 + 8 * Aa ∧
    2 * Ea.card ≤ 10710 + 7 * Aa + 2 * tria + 4 * Ia := by
  intro G Aa Sa tria Ia
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := Gv_card X hX ha
  have Ale : ∀ g ∈ G, (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤ 2 :=
    fun g hg => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (partner_le X c edges (G3 g hg).1 (G3 g hg).2)
  let N (g : Finset α) := (G.filter (fun q => c q = c g)).erase g
  let W (g : Finset α) := (N g).filter (fun q => (g ∩ q).card ≠ 2 ∧
    ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
      (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
  let Eg (g : Finset α) := Ea.filter (fun Y => p Y = g ∨ q Y = g)
  have aE : ∀ Y ∈ Ea, a ∈ p Y ∧ a ∈ q Y := fun Y hY =>
    mem_inter.mp (by rw [(hE Y hY).2.2.2.1]; exact mem_singleton_self a)
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card +
      (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
        (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤
        ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
      apply card_le_card; intro q hq; obtain ⟨hqG, adj⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.2.2.1.symm, mem_filter.mpr ⟨hqG, adj.2.2.2.1.symm⟩⟩, adj.2.2.2.2⟩
    have hW : W g = ((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
          (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2)) := by simp only [W, filter_filter]
    let other (Y : Finset α) := if p Y = g then q Y else p Y
    have key : ∀ Y ∈ Eg g, other Y ∈ X.powersetCard 3 ∧ c (other Y) = c g ∧
        g ∩ other Y = {a} ∧ g ∪ other Y = Y := by
      intro Y hY; obtain ⟨hYE, hg'⟩ := mem_filter.mp hY; obtain ⟨p3, q3, col, int, un⟩ := hE Y hYE
      by_cases e : p Y = g
      · simp only [other, if_pos e]; refine ⟨q3, ?_, ?_, ?_⟩ <;> rw [← e]
        · exact col.symm
        · exact int
        · exact un
      · have e2 : q Y = g := hg'.resolve_left e
        simp only [other, if_neg e]; refine ⟨p3, ?_, ?_, ?_⟩ <;> rw [← e2]
        · exact col
        · rw [inter_comm]; exact int
        · rw [union_comm]; exact un
    have hEle : (Eg g).card ≤ (((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ¬ ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧
          (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))).card := by
      apply card_le_card_of_injOn other
      · intro Y hY; obtain ⟨o3, oc, oi, ou⟩ := key Y hY; have hYE := (mem_filter.mp hY).1
        have ao : a ∈ other Y := (mem_inter.mp (by rw [oi]; exact mem_singleton_self a)).2
        have ne : other Y ≠ g := fun h => by
          rw [h, inter_self] at oi; have := (mem_powersetCard.mp g3).2; rw [oi, card_singleton] at this; omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr
          ⟨mem_filter.mpr ⟨o3, ao⟩, oc⟩⟩, by rw [oi, card_singleton]; omega⟩, ?_⟩
        exact no_middle g3 oi ou (clean Y hYE)
      · intro Y hY Z hZ e; rw [← (key Y hY).2.2.2, ← (key Z hZ).2.2.2]; exact congrArg (g ∪ ·) e
    rw [hW]; omega
  have step2 : 2 * Ea.card ≤ ∑ g ∈ G, (Eg g).card := by
    rw [exchange G Ea (fun g Y => p Y = g ∨ q Y = g)]
    calc 2 * Ea.card = ∑ _Y ∈ Ea, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun Y hY => by
          obtain ⟨p3, q3, -, int, -⟩ := hE Y hY
          have ne : p Y ≠ q Y := fun h => by
            rw [h, inter_self] at int; have := (mem_powersetCard.mp q3).2; rw [int, card_singleton] at this; omega
          have sub : ({p Y, q Y} : Finset (Finset α)) ⊆ G.filter (fun g => p Y = g ∨ q Y = g) := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨p3, (aE Y hY).1⟩, Or.inl rfl⟩
            · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨q3, (aE Y hY).2⟩, Or.inr rfl⟩
          have := card_le_card sub; rw [card_pair ne] at this; exact this
  -- Distance-two / four-cycle bound `2 * good.card ≤ ∑ W + 4 * Ia`
  let adj (g w : Finset α) : Prop := a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2
  let isGood (h : Finset α) : Prop :=
    ∃ w₁ ∈ G.filter (adj h), ∃ w₂ ∈ G.filter (adj h), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2
  let good := G.filter isGood
  have pair2 : ∀ (s : Finset (Finset α)), s.card ≤ 2 → ∀ u ∈ s, ∀ v ∈ s, ∀ u' ∈ s, ∀ v' ∈ s,
      u ≠ v → u' ≠ v' → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    intro s hs u hu v hv u' hu' v' hv' huv huv'
    have mem2 : ∀ z ∈ s, z = u' ∨ z = v' := by
      intro z hz; by_contra hne; push Not at hne
      have sub : ({z, u', v'} : Finset (Finset α)) ⊆ s := fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
      have := card_le_card sub; rw [card_eq_three.mpr ⟨z, u', v', hne.1, hne.2, huv', rfl⟩] at this; omega
    rcases mem2 u hu with e1 | e1 <;> rcases mem2 v hv with e2 | e2
    · exact absurd (e1.trans e2.symm) huv
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · exact absurd (e1.trans e2.symm) huv
  have goodpair : ∀ h ∈ G, ∀ w ∈ G.filter (adj h), ∀ v ∈ G.filter (adj h), w ≠ v →
      isGood h → (w ∩ v).card ≠ 2 := by
    intro h hh w hw v hv wv ⟨w₁, h1, w₂, h2, n12, i12⟩
    rcases pair2 _ (Ale h hh) w hw v hv w₁ h1 w₂ h2 wv n12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact i12
    · rw [e1, e2, inter_comm]; exact i12
  have T1 : 2 * good.card ≤ ∑ h ∈ good, (G.filter (adj h)).offDiag.card := by
    calc 2 * good.card = ∑ _h ∈ good, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun h hh => by
          obtain ⟨-, w₁, h1, w₂, h2, ne, -⟩ := mem_filter.mp hh
          have sub : ({(w₁, w₂), (w₂, w₁)} : Finset (Finset α × Finset α)) ⊆ (G.filter (adj h)).offDiag := by
            intro y hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_offDiag.mpr ⟨h1, h2, ne⟩
            · exact mem_offDiag.mpr ⟨h2, h1, ne.symm⟩
          have := card_le_card sub; rw [card_pair (fun e => ne (Prod.mk.inj e).1)] at this; exact this
  have T2 : ∑ h ∈ good, (G.filter (adj h)).offDiag.card =
      ∑ y ∈ G ×ˢ G, (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card := by
    refine (sum_congr rfl fun h _ => ?_).trans (exchange good (G ×ˢ G) (fun h y => y ∈ (G.filter (adj h)).offDiag))
    congr 1; ext y; simp only [mem_filter]
    exact ⟨fun hy => ⟨mem_product.mpr ⟨(mem_filter.mp (mem_offDiag.mp hy).1).1,
      (mem_filter.mp (mem_offDiag.mp hy).2.1).1⟩, hy⟩, fun k => k.2⟩
  have fib_le : ∀ y ∈ G ×ˢ G, (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card ≤
      (if y.2 ∈ W y.1 then 1 else 0) +
      (if 2 ≤ (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card then 1 else 0) := by
    intro y hy; obtain ⟨y1G, -⟩ := mem_product.mp hy
    have le2 : (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card ≤ 2 := by
      refine (card_le_card ?_).trans (Ale y.1 y1G)
      intro h hh; obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨(mem_filter.mp hgood).1, adjR_symm (mem_filter.mp (mem_offDiag.mp hy').1).2⟩
    by_cases pos : (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card = 0
    · rw [pos]; exact Nat.zero_le _
    · obtain ⟨h, hh⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨hgood, hy'⟩ := mem_filter.mp hh
      obtain ⟨hG', gd⟩ := mem_filter.mp hgood
      obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy'
      have a1 := (mem_filter.mp m1).2; have a2 := (mem_filter.mp m2).2
      have inW : y.2 ∈ W y.1 := mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm ne, mem_filter.mpr ⟨(mem_filter.mp m2).1,
        a2.2.2.2.1.symm.trans a1.2.2.2.1⟩⟩, goodpair h hG' y.1 m1 y.2 m2 ne gd, h,
        (G3 h hG').1, adjR_symm a1, adjR_symm a2⟩
      rw [if_pos inW]; split_ifs <;> omega
  have T3 := sum_le_sum fib_le
  rw [sum_add_distrib, ← card_filter, ← card_filter, card_filter_prod G G (fun g q => q ∈ W g)] at T3
  have Wsub : ∀ g ∈ G, G.filter (fun q => q ∈ W g) = W g := fun g _ => by
    ext q; simp only [mem_filter]
    exact ⟨fun k => k.2, fun k => ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp k).1).2).1, k⟩⟩
  rw [show (∑ g ∈ G, (G.filter (fun q => q ∈ W g)).card) = ∑ g ∈ G, (W g).card from
    sum_congr rfl fun g hg => by rw [Wsub g hg]] at T3
  have key : ∀ y ∈ (G ×ˢ G).filter (fun y => 2 ≤ (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card),
      a ∈ y.1 ∧ a ∈ y.2 ∧ y.1 ∩ y.2 = {a} ∧ (y.1 ∪ y.2).erase a ∈ (X.erase a).powersetCard 4 ∧
      (∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, (y.1 ∪ y.2).erase a = {b₁, b₂, b₃, b₄} ∧
        c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧ c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) ∧
      y.1.erase a ∈ ((((y.1 ∪ y.2).erase a).powersetCard 2).filter (fun e => 4 ≤
        ((((y.1 ∪ y.2).erase a).powersetCard 2).filter (fun e' => c (insert a e') = c (insert a e))).card)) := by
    intro y hy; obtain ⟨hy, two⟩ := mem_filter.mp hy; obtain ⟨y1G, y2G⟩ := mem_product.mp hy
    obtain ⟨h, hh, h', hh', hne⟩ := one_lt_card.mp (show 1 < (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card by omega)
    obtain ⟨hgood, hy1⟩ := mem_filter.mp hh; obtain ⟨hG1, gd⟩ := mem_filter.mp hgood
    obtain ⟨hgood', hy2⟩ := mem_filter.mp hh'; obtain ⟨hG2, -⟩ := mem_filter.mp hgood'
    obtain ⟨m1, m2, ne⟩ := mem_offDiag.mp hy1; obtain ⟨m1', m2', -⟩ := mem_offDiag.mp hy2
    exact ⟨(G3 y.1 y1G).2, (G3 y.2 y2G).2, two_middles X c edges (G3 y.1 y1G).1 (G3 y.2 y2G).1
      (G3 h hG1).1 (G3 h' hG2).1 (mem_filter.mp m1).2 (mem_filter.mp m2).2 (mem_filter.mp m1').2
      (mem_filter.mp m2').2 ne (goodpair h hG1 y.1 m1 y.2 m2 ne gd) hne⟩
  have T4 : ((G ×ˢ G).filter (fun y => 2 ≤ (good.filter (fun h => y ∈ (G.filter (adj h)).offDiag)).card)).card ≤ 4 * Ia := by
    apply card_le_mul_card_image_of_maps_to (f := fun y => (y.1 ∪ y.2).erase a)
    · intro y hy; obtain ⟨-, -, -, hQ, cyc, -⟩ := key y hy; exact mem_filter.mpr ⟨hQ, cyc⟩
    · intro Q hQ
      refine le_trans ?_ (big_le_four X c edges ha (mem_filter.mp hQ).1)
      apply card_le_card_of_injOn (fun y => y.1.erase a)
      · intro y hy; obtain ⟨hy, e⟩ := mem_filter.mp hy; obtain ⟨-, -, -, -, -, big⟩ := key y hy
        have e' : (y.1 ∪ y.2).erase a = Q := e; rw [e'] at big; exact big
      · intro y hy y' hy' e
        obtain ⟨hy, ey⟩ := mem_filter.mp hy; obtain ⟨hy', ey'⟩ := mem_filter.mp hy'
        obtain ⟨a1, a2, i12, -⟩ := key y hy; obtain ⟨a1', a2', i12', -⟩ := key y' hy'
        have e1 : y.1 = y'.1 := by
          have e0 : y.1.erase a = y'.1.erase a := e; rw [← insert_erase a1, e0, insert_erase a1']
        have ey0 : (y.1 ∪ y.2).erase a = Q := ey; have ey0' : (y'.1 ∪ y'.2).erase a = Q := ey'
        exact Prod.ext e1 (by rw [recover i12 a2, recover i12' a2', ey0, ey0', e1])
  have hgoodW : 2 * good.card ≤ (∑ g ∈ G, (W g).card) + 4 * Ia := by omega
  let tri := G.filter fun g => 2 ≤ (G.filter (adj g)).card ∧ ¬ isGood g
  have step5' : ∀ g ∈ G, (G.filter (adj g)).card ≤
      1 + (if g ∈ good then 1 else 0) + (if g ∈ tri then 1 else 0) := by
    intro g hg; have := Ale g hg
    by_cases hg2 : isGood g
    · rw [if_pos (mem_filter.mpr ⟨hg, hg2⟩), if_neg (fun h => (mem_filter.mp h).2.2 hg2)]; omega
    · rw [if_neg (fun h => hg2 (mem_filter.mp h).2)]
      by_cases h2 : 2 ≤ (G.filter (adj g)).card
      · rw [if_pos (mem_filter.mpr ⟨hg, h2, hg2⟩)]; omega
      · rw [if_neg (fun h => h2 (mem_filter.mp h).2.1)]; omega
  have s5 := sum_le_sum step5'
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Gcard] at s5
  have hgood_sum : (∑ g ∈ G, if g ∈ good then 1 else 0) = good.card := by
    rw [← card_filter]; congr 1; ext g; simp only [mem_filter, good]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have htri_sum : (∑ g ∈ G, if g ∈ tri then 1 else 0) = tria := by
    rw [← card_filter]
    have h1 : G.filter (· ∈ tri) = tri := by
      ext g; simp only [mem_filter, tri]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [h1]
  rw [hgood_sum, htri_sum] at s5
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := fun g hg =>
    card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  have hvb4 : 2 * Ea.card + 3 * Aa ≤ Sa + 1260 + 2 * tria + 4 * Ia := by
    change (∑ g ∈ G, (Eg g).card) + (∑ g ∈ G, (W g).card) + Aa ≤ Sa at s1
    change Aa ≤ 630 * 1 + good.card + tria at s5
    omega
  -- Per-color decomposition for bounds (2) and (3)!
  let R := G.image c
  let Sr (r : ℝ) := G.filter fun T => c T = r
  let Ar (r : ℝ) := ∑ g ∈ Sr r, (G.filter (adj g)).card
  have hSa_eq : Sa = ∑ r ∈ R, (Sr r).card * ((Sr r).card - 1) := by
    dsimp only [Sa]
    rw [← sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT)]
    apply sum_congr rfl; intro r _
    have hcongr : ∀ T ∈ Sr r, ((G.filter (fun q => c q = c T)).card - 1) = ((Sr r).card - 1) := by
      intro T hT; have hcT : c T = r := (mem_filter.mp hT).2; simp only [Sr, hcT]
    rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
  have hAa_eq : Aa = ∑ r ∈ R, Ar r :=
    (sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT)
      (f := fun g => (G.filter (adj g)).card)).symm
  have hsum_m : (∑ r ∈ R, (Sr r).card) = 630 := by
    have hf := sum_card_fiberwise_eq_card_filter (s := G) (t := R) (g := c)
    rw [filter_eq_self.mpr fun T hT => mem_image_of_mem c hT, Gcard] at hf; exact hf
  have hAr_le (r : ℝ) : Ar r ≤ 2 * (Sr r).card := by
    calc Ar r ≤ ∑ _g ∈ Sr r, 2 := sum_le_sum fun g hg => Ale g (mem_filter.mp hg).1
      _ = 2 * (Sr r).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h4m_le (r : ℝ) : 4 * (Sr r).card ≤ 72 + Ar r := by
    have hdeg_le (b : α) (hb : b ∈ X.erase a) : ((Sr r).filter (b ∈ ·)).card ≤ 2 := by
      have hba : b ≠ a := (mem_erase.mp hb).1; have hbX : b ∈ X := (mem_erase.mp hb).2
      have hB2 : ({a, b} : Finset α).card = 2 := card_pair hba.symm
      have hBX : ({a, b} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hbX)
      refine (card_le_card ?_).trans (edge_fiber X {a, b} c r hB2 (edges _ hBX hB2 r))
      intro T hT; obtain ⟨hTr, hbT⟩ := mem_filter.mp hT; obtain ⟨hTG, hcT⟩ := mem_filter.mp hTr
      obtain ⟨hT3, haT⟩ := G3 T hTG
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hT3, ?_⟩, hcT⟩
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact haT
      · rw [mem_singleton.mp hz]; exact hbT
    have hsum_d : (∑ b ∈ X.erase a, ((Sr r).filter (b ∈ ·)).card) = 2 * (Sr r).card := by
      rw [exchange (X.erase a) (Sr r) (fun b T => b ∈ T)]
      have each (T : Finset α) (hT : T ∈ Sr r) : ((X.erase a).filter (· ∈ T)).card = 2 := by
        obtain ⟨hT3, haT⟩ := G3 T (mem_filter.mp hT).1
        obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
        have heq : (X.erase a).filter (· ∈ T) = T.erase a := by
          ext z; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hTX h.2⟩, h.2⟩⟩
        rw [heq, card_erase_of_mem haT, hTc]
      rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]
    have hstep (b : α) (hb : b ∈ X.erase a) :
        2 * ((Sr r).filter (b ∈ ·)).card ≤
        2 + ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1) := by
      have hd := hdeg_le b hb
      generalize ((Sr r).filter (b ∈ ·)).card = d at hd
      interval_cases d <;> decide
    have hsum2 := sum_le_sum hstep
    rw [← mul_sum, hsum_d, sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at hsum2
    have hquad_le : (∑ b ∈ X.erase a, ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1)) ≤ Ar r := by
      have h1 : (∑ b ∈ X.erase a, ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1)) =
          ∑ g ∈ Sr r, ∑ b ∈ (X.erase a).filter (· ∈ g), (((Sr r).filter (b ∈ ·)).erase g).card := by
        have step (b : α) : ((Sr r).filter (b ∈ ·)).card * (((Sr r).filter (b ∈ ·)).card - 1) =
            ∑ g ∈ Sr r, if b ∈ g then (((Sr r).filter (b ∈ ·)).erase g).card else 0 := by
          rw [← sum_filter]
          have hcongr : ∀ g ∈ (Sr r).filter (b ∈ ·),
              (((Sr r).filter (b ∈ ·)).erase g).card = (((Sr r).filter (b ∈ ·)).card - 1) := fun g hg =>
            card_erase_of_mem hg
          rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
        rw [sum_congr rfl fun b _ => step b, sum_comm]
        apply sum_congr rfl; intro g _; rw [sum_filter]
      rw [h1]
      apply sum_le_sum; intro g hg
      obtain ⟨hgG, hcg⟩ := mem_filter.mp hg
      obtain ⟨hg3, hag⟩ := G3 g hgG
      have hgc := (mem_powersetCard.mp hg3).2
      have hdisj : ((X.erase a).filter (· ∈ g) : Set α).PairwiseDisjoint
          (fun b => ((Sr r).filter (b ∈ ·)).erase g) := by
        intro b1 hb1 b2 hb2 hne
        rw [Function.onFun, disjoint_left]
        intro w hw1 hw2
        obtain ⟨hwg, hw1'⟩ := mem_erase.mp hw1; obtain ⟨hwS, hb1w⟩ := mem_filter.mp hw1'
        obtain ⟨_, hw2'⟩ := mem_erase.mp hw2; obtain ⟨_, hb2w⟩ := mem_filter.mp hw2'
        have hb1a : b1 ≠ a := (mem_erase.mp (mem_filter.mp hb1).1).1
        have hb2a : b2 ≠ a := (mem_erase.mp (mem_filter.mp hb2).1).1
        have hb1g : b1 ∈ g := (mem_filter.mp hb1).2
        have hb2g : b2 ∈ g := (mem_filter.mp hb2).2
        have haw : a ∈ w := (G3 w (mem_filter.mp hwS).1).2
        have hwc : w.card = 3 := (mem_powersetCard.mp (G3 w (mem_filter.mp hwS).1).1).2
        have hsub3 : ({a, b1, b2} : Finset α) ⊆ g ∩ w := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨hag, haw⟩
          · exact mem_inter.mpr ⟨hb1g, hb1w⟩
          · exact mem_inter.mpr ⟨hb2g, hb2w⟩
        have hc3 := card_le_card hsub3
        rw [card_eq_three.mpr ⟨a, b1, b2, hb1a.symm, hb2a.symm, hne, rfl⟩] at hc3
        have e1 := eq_of_subset_of_card_le inter_subset_left (by omega : g.card ≤ (g ∩ w).card)
        have e2 := eq_of_subset_of_card_le inter_subset_right (by omega : w.card ≤ (g ∩ w).card)
        exact hwg (e2.symm.trans e1)
      rw [← card_biUnion hdisj]
      apply card_le_card; intro w hw
      obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
      obtain ⟨hwg, hwb'⟩ := mem_erase.mp hwb; obtain ⟨hwS, hbw⟩ := mem_filter.mp hwb'
      obtain ⟨hwG, hcw⟩ := mem_filter.mp hwS; obtain ⟨hw3, haw⟩ := G3 w hwG
      have hba : b ≠ a := (mem_erase.mp (mem_filter.mp hb).1).1
      have hbg : b ∈ g := (mem_filter.mp hb).2
      have hsub2 : ({a, b} : Finset α) ⊆ g ∩ w := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hag, haw⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hbg, hbw⟩
      have hge2 := card_le_card hsub2; rw [card_pair hba.symm] at hge2
      have hlt3 : (g ∩ w).card < 3 := by
        by_contra! hge3
        have hwc := (mem_powersetCard.mp hw3).2
        have e1 := eq_of_subset_of_card_le inter_subset_left (by omega : g.card ≤ (g ∩ w).card)
        have e2 := eq_of_subset_of_card_le inter_subset_right (by omega : w.card ≤ (g ∩ w).card)
        exact hwg (e2.symm.trans e1)
      exact mem_filter.mpr ⟨hwG, hag, haw, hwg.symm, hcg.trans hcw.symm, by omega⟩
    omega
  have hSa_le : Sa ≤ 10710 + 9 * Aa := by
    rw [hSa_eq, hAa_eq]
    calc ∑ r ∈ R, (Sr r).card * ((Sr r).card - 1)
        ≤ ∑ r ∈ R, (17 * (Sr r).card + 9 * Ar r) :=
          sum_le_sum fun r _ => nat_mk_bound1 (h4m_le r) (hAr_le r)
      _ = 17 * (∑ r ∈ R, (Sr r).card) + 9 * (∑ r ∈ R, Ar r) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 10710 + 9 * (∑ r ∈ R, Ar r) := by rw [hsum_m]
  have hAr_sub (r : ℝ) : Ar r - (Sr r).card ≤
      (∑ g ∈ Sr r, if g ∈ good then 1 else 0) + (∑ g ∈ Sr r, if g ∈ tri then 1 else 0) := by
    have hsum := sum_le_sum (s := Sr r) fun g hg => step5' g (mem_filter.mp hg).1
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
    change Ar r ≤ _ at hsum
    omega
  have hSa_le2 : Sa ≤ Aa + 2 * good.card + 2 * tria + 10710 + 7 * Aa := by
    have hsum_sub : (∑ r ∈ R, (Ar r - (Sr r).card)) ≤ good.card + tria := by
      calc ∑ r ∈ R, (Ar r - (Sr r).card)
          ≤ ∑ r ∈ R, ((∑ g ∈ Sr r, if g ∈ good then 1 else 0) +
              (∑ g ∈ Sr r, if g ∈ tri then 1 else 0)) := sum_le_sum fun r _ => hAr_sub r
        _ = (∑ r ∈ R, ∑ g ∈ Sr r, if g ∈ good then 1 else 0) +
            (∑ r ∈ R, ∑ g ∈ Sr r, if g ∈ tri then 1 else 0) := sum_add_distrib
        _ = (∑ g ∈ G, if g ∈ good then 1 else 0) + (∑ g ∈ G, if g ∈ tri then 1 else 0) := by
            rw [sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT),
                sum_fiberwise_of_maps_to (g := c) (t := R) (fun T hT => mem_image_of_mem c hT)]
        _ = good.card + tria := by rw [hgood_sum, htri_sum]
    have hbound : Sa ≤ Aa + 2 * (∑ r ∈ R, (Ar r - (Sr r).card)) + 10710 + 7 * Aa := by
      rw [hSa_eq, hAa_eq]
      calc ∑ r ∈ R, (Sr r).card * ((Sr r).card - 1)
          ≤ ∑ r ∈ R, (Ar r + 2 * (Ar r - (Sr r).card) + 17 * (Sr r).card + 7 * Ar r) :=
            sum_le_sum fun r _ => nat_mk_bound2 (h4m_le r) (hAr_le r)
        _ = (∑ r ∈ R, Ar r) + 2 * (∑ r ∈ R, (Ar r - (Sr r).card)) +
            17 * (∑ r ∈ R, (Sr r).card) + 7 * (∑ r ∈ R, Ar r) := by
            simp only [sum_add_distrib, ← mul_sum]
        _ = (∑ r ∈ R, Ar r) + 2 * (∑ r ∈ R, (Ar r - (Sr r).card)) + 10710 + 7 * (∑ r ∈ R, Ar r) := by
            rw [hsum_m]
    omega
  refine ⟨hvb4, ?_, ?_⟩
  · change _ ≤ _ at s1; omega
  · change _ ≤ _ at s1; omega

section GlobalCount
variable {α : Type*} [DecidableEq α]

lemma adj_lower4 (X : Finset α) (c : Finset α → ℝ) :
    2 * ((X.powersetCard 4).filter (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card
      + 2 * ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card
      + 2 * ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)).card ≤
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
  have maps : ∀ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2), x.1 ∪ x.2 ∈ X.powersetCard 4 := by
    intro x hx
    obtain ⟨hx, -, -, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    have u := card_union_add_card_inter x.1 x.2
    exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩
  rw [card_eq_sum_card_fiberwise maps, card_filter, card_filter, card_filter, mul_sum, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨qx, q4⟩ := mem_powersetCard.mp hQ
  have fp : ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) ⊆
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q) := by
    intro x hx
    obtain ⟨hx, ne, col⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    obtain ⟨int, un⟩ := two_faces q4 s1 s2 c1 c2 (Ne.symm ne)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨s1.trans qx, c1⟩,
      mem_powersetCard.mpr ⟨s2.trans qx, c2⟩⟩, ne, col, int⟩, un⟩
  have fpc := card_le_card fp
  by_cases six : 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q)).card
  · rw [if_pos six]; split_ifs <;> omega
  · rw [if_neg six]
    by_cases hM : 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    · rw [if_pos hM]; split_ifs <;> omega
    rw [if_neg hM]
    by_cases bad : ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    · rw [if_pos bad]
      simp only [Set.InjOn, not_forall] at bad
      obtain ⟨p, hp, q, hq, col, ne⟩ := bad
      have hp' := mem_powersetCard.mp (mem_coe.mp hp)
      have hq' := mem_powersetCard.mp (mem_coe.mp hq)
      obtain ⟨int, un⟩ := two_faces q4 hp'.1 hq'.1 hp'.2 hq'.2 ne
      have p3 : p ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hp'.1.trans qx, hp'.2⟩
      have q3 : q ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hq'.1.trans qx, hq'.2⟩
      have sub : ({(p, q), (q, p)} : Finset (Finset α × Finset α)) ⊆
          ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p3, q3⟩, Ne.symm ne, col.symm, int⟩, un⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q3, p3⟩, ne, col,
            by rw [inter_comm]; exact int⟩, by rw [union_comm]; exact un⟩
      have two : ({(p, q), (q, p)} : Finset (Finset α × Finset α)).card = 2 :=
        card_pair (fun h => ne (Prod.mk.inj h).1)
      have := card_le_card sub
      omega
    · rw [if_neg bad]; omega

theorem radius_energy (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (P : ℕ)
    (hPM : P ≤ ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card)
    (hIP : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card) ≤ 14 * P) :
    let Def := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
    let S := ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1)
    (∃ Y ⊆ X, Y.card = 5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) ∨
    (16763220 + 1076 * Def ≤ 56 * S) := by
  intro Def S
  by_cases ex : ∃ Y ⊆ X, Y.card = 5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  · exact Or.inl ex
  right
  have no : ∀ Y ⊆ X, Y.card = 5 → ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) :=
    fun Y h1 h2 h3 => ex ⟨Y, h1, h2, h3⟩
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d ∈ D, d ⊆ Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have hEa_prop : ∀ a ∈ X, ∀ Y ∈ Ea a, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y := by
    intro a _ Y hY
    obtain ⟨hYE, aI⟩ := mem_filter.mp hY
    obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
    obtain ⟨b, hb⟩ := card_eq_one.mp i1
    rw [hb, mem_singleton] at aI
    rw [← aI] at hb
    exact ⟨p3, q3, col, hb, un⟩
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      (((X.powersetCard 3).filter (a ∈ ·)).filter (fun g =>
        2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
    intro a ha
    exact vertex_bound X c hX edges ha (Ea a) p q (hEa_prop a ha)
      (fun Y hY => clean Y (mem_filter.mp hY).1)
  have vba : ∀ a ∈ X,
      let G := (X.powersetCard 3).filter (a ∈ ·)
      let Aa := ∑ g ∈ G, (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card
      let Sa := ∑ g ∈ G, ((G.filter (fun q => c q = c g)).card - 1)
      let tria := (G.filter (fun g => 2 ≤ (G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ G.filter (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
        Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
        c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
      2 * (Ea a).card + 3 * Aa ≤ Sa + 1260 + 2 * tria + 4 * Ia ∧
      2 * (Ea a).card ≤ 10710 + 8 * Aa ∧
      2 * (Ea a).card ≤ 10710 + 7 * Aa + 2 * tria + 4 * Ia := by
    intro a ha
    exact vertex_bound_all X c hX edges ha (Ea a) p q (hEa_prop a ha)
      (fun Y hY => clean Y (mem_filter.mp hY).1)
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y), card_eq_sum_ones E]
    apply sum_congr rfl; intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z; simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA_eq : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card =
      2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
          (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
        (fun v2ₑ v3ₑ => a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter (fun v3ₑ => a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)).card = 0 := by
        apply sum_eq_zero; intro g hg
        apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl; intro g _
      congr 1; ext x; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
    rw [← sum_filter_add_sum_filter_not (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)]
    have hz : ∑ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => ¬ (x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)),
        (X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card = 0 := by
      apply sum_eq_zero; intro x hx
      apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro a _ h
      exact (mem_filter.mp hx).2 ⟨Ne.symm h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2⟩
    rw [hz, add_zero, card_eq_sum_ones, mul_sum]
    apply sum_congr rfl; intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have hfx : X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2) = x.1 ∩ x.2 := by
      ext z; simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩⟩
    rw [hfx, int, mul_one]
  have sumT : ∑ a ∈ X, (((X.powersetCard 3).filter (a ∈ ·)).filter (fun g =>
      2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
      ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
         w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤
      16 * ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).filter
        (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)).card ∧
        ¬ (∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun w₀ => a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2),
           w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl; intro a _; rw [filter_filter]
  have total := sum_le_sum vb
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total
  rw [sumE, sumA_eq] at total
  have total4 := sum_le_sum fun a ha => (vba a ha).1
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total4
  rw [sumE, sumA_eq] at total4
  have total_lin1 := sum_le_sum fun a ha => (vba a ha).2.1
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total_lin1
  rw [sumE, sumA_eq] at total_lin1
  have total_lin2 := sum_le_sum fun a ha => (vba a ha).2.2
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hX] at total_lin2
  rw [sumE, sumA_eq] at total_lin2
  have shadow := shadow_budget X D hX dX
  have naive := shadow_naive X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower4 X c
  rw [← hD] at low
  have up := OMA.DenseManyDefH1.adj_upper_def X c hX edges
  omega

end GlobalCount

end OMA.DiskIncidences

/- A finite upper bound for the sum of squared degrees. -/

namespace RadiusEnergy

private theorem sorted (a b middle d : List ℕ) (t i j : ℕ) (lt : i ≤ j)
    (ab : a[t]?.getD 0 ≤ b[t]?.getD 0)
    (bc : b[t]?.getD 0 ≤ middle[t]?.getD 0)
    (cd : middle[t]?.getD 0 ≤ d[t]?.getD 0) :
    (if i ≤ 13 then a else if i ≤ 22 then b else if i ≤ 31 then middle else d)[t]?.getD 0 ≤
    (if j ≤ 13 then a else if j ≤ 22 then b else if j ≤ 31 then middle else d)[t]?.getD 0 := by
  split_ifs <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9500000 in
theorem budget :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ t < 64, ∀ i j, i ≤ j → j ≤ 36 → f i t ≤ f j t) ∧
      (∀ t < 64, ∀ m, 1 ≤ m → m ≤ t → m ≤ 36 →
        min (3*m*t) (m^2 + 4*m + 12*(t-m) + f m (t-m)) ≤ f m t) ∧
      (∀ t, 1 ≤ t → t < 64 → 2 * f 36 t < 83*t) := by
  let r₁ : List ℕ := [0,3,12,21,36,47,68,84,102,129,150,167,200,228,252,275,314,347,376,399,440,480,516,551,576,623,668,709,744,783,820,872,920,967,1004,1050,1088,1145,1198,1245,1296,1345,1386,1436,1496,1555,1604,1662,1712,1764,1810,1875,1934,1997,2058,2111,2173,2223,2262,2301,2340,2379,2418,2457]
  let r₂ : List ℕ := [0,3,12,21,36,47,68,84,102,129,150,167,200,228,252,285,320,357,396,437,480,525,572,587,608,629,668,709,744,783,820,872,920,967,1004,1050,1088,1145,1198,1245,1296,1345,1386,1436,1496,1555,1604,1662,1712,1764,1810,1875,1934,1997,2058,2111,2173,2223,2276,2347,2408,2478,2540,2604]
  let r₃ : List ℕ := [0,3,12,21,36,47,68,84,102,129,150,167,200,228,252,285,320,357,396,437,480,525,572,621,672,725,780,837,896,957,1020,1085,1100,1121,1142,1169,1192,1225,1253,1283,1322,1355,1386,1436,1496,1555,1604,1662,1712,1764,1810,1875,1934,2001,2078,2129,2182,2237,2294,2353,2414,2478,2542,2604]
  let r₄ : List ℕ := [0,3,12,21,36,47,68,84,102,129,150,167,200,228,252,285,320,357,396,437,480,525,572,621,672,725,780,837,896,957,1020,1085,1152,1221,1292,1365,1440,1455,1476,1497,1524,1547,1580,1608,1638,1677,1710,1739,1784,1824,1860,1905,1952,2001,2078,2129,2182,2237,2294,2353,2414,2478,2542,2609]
  let f (m t : ℕ) :=
    (if m ≤ 13 then r₁ else if m ≤ 22 then r₂ else if m ≤ 31 then r₃ else r₄)[t]?.getD 0
  let step (t i : ℕ) : Bool :=
    let m := i+1
    decide (min (3*m*t) (m^2 + 4*m + 12*(t-m) + f m (t-m)) ≤ f m t)
  let row (t : ℕ) : Bool :=
    decide (f 13 t ≤ f 22 t ∧ f 22 t ≤ f 31 t ∧ f 31 t ≤ f 36 t ∧
      (t = 0 ∨ 2 * f 36 t < 83*t)) &&
      (List.range (min 36 t)).all (step t)
  have cert : (List.range 64).all row = true := by
    dsimp only [row,step,f,r₁,r₂,r₃,r₄]
    decide +kernel
  have ht (t : ℕ) (h : t < 64) := List.all_eq_true.mp cert t (List.mem_range.mpr h)
  have facts (t : ℕ) (h : t < 64) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (ht t h)).1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t small i j ij _
    obtain ⟨a,b,c,_⟩ := facts t small
    exact sorted r₁ r₂ r₃ r₄ t i j ij a b c
  · intro t small m hm mt cap
    obtain _|i := m
    · contradiction
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (ht t small)).2 i
      (List.mem_range.mpr (by omega)))
  · intro t pos small
    exact (facts t small).2.2.2.resolve_left (by omega)

end RadiusEnergy

/- Removing a largest star from a family of triples. -/

open Finset
open scoped Classical

namespace RadiusEnergy

variable {α : Type*} [DecidableEq α]

theorem sum_degrees (X : Finset α) (F : Finset (Finset α)) (h : F ⊆ X.powersetCard 3) :
    ∑ a ∈ X, (F.filter (a ∈ ·)).card = 3 * F.card := by
  have e (T : Finset α) (hT : T ∈ F) : (X.filter (· ∈ T)).card = 3 := by
    obtain ⟨tx,tc⟩ := mem_powersetCard.mp (h hT)
    have eq : X.filter (· ∈ T) = T := by
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hh => tx hh)
    rw [eq,tc]
  rw [OMA.DenseMany.exchange X F (fun a T => a ∈ T)]
  exact (sum_congr rfl e).trans (by rw [sum_const,smul_eq_mul,mul_comm])

theorem low_energy (X : Finset α) (F : Finset (Finset α))
    (h : F ⊆ X.powersetCard 3) (m : ℕ) (hm : ∀ x ∈ X, (F.filter (x ∈ ·)).card ≤ m) :
    ∑ a ∈ X, (F.filter (a ∈ ·)).card ^ 2 ≤ 3*m*F.card := by
  calc
    _ ≤ ∑ a ∈ X, m * (F.filter (a ∈ ·)).card := by
      apply sum_le_sum
      intro a ha
      rw [sq]
      exact Nat.mul_le_mul_right _ (hm a ha)
    _ = _ := by rw [← mul_sum, sum_degrees X F h]; ring

theorem remove_star (X : Finset α) (F : Finset (Finset α)) (h : F ⊆ X.powersetCard 3)
    (pair : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (F.filter (fun T => a ∈ T ∧ b ∈ T)).card ≤ 2)
    (a : α) (ha : a ∈ X) :
    let J := F.filter (a ∉ ·)
    let m := (F.filter (a ∈ ·)).card
    (∑ x ∈ X, (F.filter (x ∈ ·)).card ^ 2) ≤ m^2 + 4*m + 12*J.card +
      ∑ x ∈ X, (J.filter (x ∈ ·)).card ^ 2 := by
  intro J m
  let K := F.filter (a ∈ ·)
  have jk : J ⊆ X.powersetCard 3 := (filter_subset _ F).trans h
  have kk : K ⊆ X.powersetCard 3 := (filter_subset _ F).trans h
  have sK : (∑ x ∈ X.erase a, (K.filter (x ∈ ·)).card) = 2*m := by
    have mass := sum_degrees X K kk
    have at_a : K.filter (a ∈ ·) = K :=
      filter_true_of_mem fun _ hx => (mem_filter.mp hx).2
    rw [← sum_erase_add _ _ ha,at_a] at mass
    change _ = 2*K.card
    omega
  have sJ : (∑ x ∈ X.erase a, (J.filter (x ∈ ·)).card) ≤ 3*J.card := by
    rw [← sum_degrees X J jk]
    exact sum_le_sum_of_subset (erase_subset _ _)
  have pt (x : α) (hx : x ∈ X.erase a) : (F.filter (x ∈ ·)).card^2 ≤
      2*(K.filter (x ∈ ·)).card + 4*(J.filter (x ∈ ·)).card + (J.filter (x ∈ ·)).card^2 := by
    obtain ⟨xa,xx⟩ := mem_erase.mp hx
    have lim : (K.filter (x ∈ ·)).card ≤ 2 := by
      unfold K
      rw [filter_filter]
      exact pair a ha x xx (Ne.symm xa)
    have part : (K.filter (x ∈ ·)).card + (J.filter (x ∈ ·)).card = (F.filter (x ∈ ·)).card := by
      unfold K J
      rw [filter_comm (p := fun T => a ∈ T),filter_comm (p := fun T => a ∉ T)]
      exact card_filter_add_card_filter_not (s := F.filter (x ∈ ·)) (fun T => a ∈ T)
    rw [← part]
    nlinarith [Nat.mul_le_mul_right (J.filter (x ∈ ·)).card lim]
  have est := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sK] at est
  have k : (∑ x ∈ X.erase a, (J.filter (x ∈ ·)).card^2) ≤ ∑ x ∈ X, (J.filter (x ∈ ·)).card^2 :=
    sum_le_sum_of_subset (erase_subset _ _)
  rw [← sum_erase_add _ _ ha]
  change _ + m^2 ≤ _
  omega

end RadiusEnergy

/- Proof of the bound for families of up to sixty three triangles. -/

open Finset
open scoped Classical
namespace RadiusEnergy

variable {α : Type*} [DecidableEq α]

theorem small_family (X : Finset α) (F : Finset (Finset α)) (h : F ⊆ X.powersetCard 3)
    (pair : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (F.filter (fun T => a ∈ T ∧ b ∈ T)).card ≤ 2)
    (cap : ∀ x ∈ X, (F.filter (x ∈ ·)).card ≤ 36)
    (pos : 0 < F.card) (small : F.card < 64) :
    2 * (∑ a ∈ X, (F.filter (a ∈ ·)).card ^ 2) < 83*F.card := by
  obtain ⟨f,mon,step,strict⟩ := budget
  suffices ind : ∀ t < 64, ∀ G : Finset (Finset α), G ⊆ F → G.card = t →
      ∀ k ≤ 36, (∀ x ∈ X, (G.filter (x ∈ ·)).card ≤ k) →
      (∑ x ∈ X, (G.filter (x ∈ ·)).card ^ 2) ≤ f k t by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (ind F.card small F (Subset.refl _) rfl 36 le_rfl cap))
      (strict F.card pos small)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro st G gf gt k bound capG
    by_cases ht : t = 0
    · have : G = ∅ := card_eq_zero.mp (gt.trans ht)
      simp [this]
    have gx := gf.trans h
    obtain ⟨T,hT⟩ := card_pos.mp (show 0 < G.card by omega)
    obtain ⟨tx,tc⟩ := mem_powersetCard.mp (gx hT)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨a,ha,big⟩ := exists_max_image X (fun x => (G.filter (x ∈ ·)).card) ⟨b,tx hb⟩
    let m := (G.filter (a ∈ ·)).card
    have bi : 1 ≤ m := le_trans
      (card_pos.mpr (show (G.filter (b ∈ ·)).Nonempty from ⟨T,mem_filter.mpr ⟨hT,hb⟩⟩)) (big b (tx hb))
    have mt : m ≤ t := gt ▸ card_le_card (filter_subset _ G)
    have mk : m ≤ k := capG a ha
    have ml : m ≤ 36 := mk.trans bound
    let J := G.filter (a ∉ ·)
    have jg : J ⊆ G := filter_subset _ G
    have jt : J.card = t-m := by
      have pe : m+J.card = G.card :=
        card_filter_add_card_filter_not (s := G) (fun x => a ∈ x)
      omega
    have jc : ∀ x ∈ X, (J.filter (x ∈ ·)).card ≤ m :=
      fun x hx => (card_le_card (filter_subset_filter _ jg)).trans (big x hx)
    have jr := ih (t-m) (by omega) (by omega) J (jg.trans gf) jt m ml jc
    have lim : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → (G.filter (fun T => i ∈ T ∧ j ∈ T)).card ≤ 2 :=
      fun i hi j hj ij => (card_le_card (filter_subset_filter _ gf)).trans (pair i hi j hj ij)
    have p := remove_star X G gx lim a ha
    change _ ≤ m^2 + 4*m + 12*J.card + ∑ x ∈ X, (J.filter (x ∈ ·)).card ^ 2 at p
    rw [jt] at p
    have l := low_energy X G gx m big
    rw [gt] at l
    refine le_trans ?_ ((step t st m bi mt ml).trans (mon t st m k mk bound))
    exact le_min l (p.trans (Nat.add_le_add_left jr _))

open OMA.DenseMany

theorem radius_cap (X : Finset α) (c : Finset α → ℝ) (size : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (r : ℝ) :
    let F := (X.powersetCard 3).filter (fun T => c T = r)
    (∀ a ∈ X, ∀ b ∈ X, a ≠ b → (F.filter (fun T => a ∈ T ∧ b ∈ T)).card ≤ 2) ∧
    (∀ x ∈ X, (F.filter (x ∈ ·)).card ≤ 36) := by
  intro F
  constructor
  · intro a ha b hb ne
    have sn : ({a,b} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hb)
    have eq := edge_fiber X {a,b} c r (card_pair ne) (edges _ sn (card_pair ne) r)
    refine le_trans (card_le_card ?_) eq
    intro T hT
    obtain ⟨hf,at1,bt1⟩ := mem_filter.mp hT
    obtain ⟨hp,cl⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,insert_subset at1 (singleton_subset_iff.mpr bt1)⟩,cl⟩
  · intro x hx
    have eq := vertex_fiber X c x r 36 (fan_le X c size edges hx r)
    refine le_trans (card_le_card ?_) eq
    intro T hT
    obtain ⟨hf,tx⟩ := mem_filter.mp hT
    obtain ⟨hp,cl⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,singleton_subset_iff.mpr tx⟩,cl⟩

end RadiusEnergy

/- Concentration of the sum of squared degrees in one radius family. -/

open Finset
open scoped Classical

namespace RadiusEnergy

variable {α : Type*} [DecidableEq α]

theorem mass (X : Finset α) (c : Finset α → ℝ) (size : X.card = 37) :
    let A := X.powersetCard 3
    let C := A.image c
    let F (r : ℝ) := A.filter (fun T => c T = r)
    (∑ r ∈ C, ∑ a ∈ X, ((F r).filter (a ∈ ·)).card ^ 2) =
      (∑ a ∈ X, ∑ T ∈ A.filter (a ∈ ·),
        (((A.filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) + 23310 := by
  intro A C F
  have count : A.card = 7770 := by
    change (X.powersetCard 3).card = _
    rw [card_powersetCard, size]
    decide
  have total : (∑ a ∈ X, (A.filter (a ∈ ·)).card) = 23310 := by
    rw [sum_degrees X A (Subset.refl _), count]
  rw [sum_comm, ← total, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  let G := A.filter (a ∈ ·)
  have eq : (∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1)) + G.card =
      ∑ T ∈ G, (G.filter (fun U => c U = c T)).card := by
    rw [show G.card = ∑ _ ∈ G, 1 by simp, ← sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    exact Nat.sub_add_cancel (card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,rfl⟩⟩)
  change _ = (∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1)) + G.card
  rw [eq, ← sum_fiberwise_of_maps_to (g := c) (t := C)
    (fun T hT => mem_image_of_mem c (mem_filter.mp hT).1)]
  apply sum_congr rfl
  intro r _
  let B := G.filter (fun T => c T = r)
  have changeR : ∀ T ∈ B, (G.filter (fun U => c U = c T)).card = B.card := by
    intro T ht
    have h : c T = r := (mem_filter.mp ht).2
    rw [h]
  have bEq : (F r).filter (a ∈ ·) = B := filter_comm _ _ _
  rw [sum_congr rfl changeR, sum_const, smul_eq_mul, bEq, sq]

theorem high_level (X : Finset α) (c : Finset α → ℝ) (size : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (D : ℕ)
    (large : 16763220 + 1076 * D ≤ 56 *
      (∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun q => c q = c g)).card - 1))) :
    ∃ r : ℝ, let F := (X.powersetCard 3).filter (fun T => c T = r)
             64 ≤ F.card ∧
             (18068580 + 1076*D)*F.card ≤ 435120*(∑ a ∈ X, (F.filter (a ∈ ·)).card^2) ∧
             ∃ a ∈ X, 14 ≤ (F.filter (a ∈ ·)).card := by
  let A := X.powersetCard 3
  let C := A.image c
  let F (r : ℝ) := A.filter (fun T => c T = r)
  let Z (r : ℝ) := ∑ a ∈ X, ((F r).filter (a ∈ ·)).card^2
  have ca : A.card = 7770 := by
    unfold A
    rw [card_powersetCard, size]
    decide
  have cmass : (∑ r ∈ C, (F r).card) = 7770 := by
    rw [← ca]
    exact (card_eq_sum_card_fiberwise (f := c) (t := C) fun _ ht => mem_image_of_mem c ht).symm
  have cne : C.Nonempty := (card_pos.mp (show 0 < A.card by omega)).image c
  have good : ∃ r ∈ C, (18068580 + 1076*D)*(F r).card ≤ 435120*Z r := by
    by_contra! f
    have cmp := sum_lt_sum_of_nonempty cne f
    rw [← mul_sum,← mul_sum,cmass] at cmp
    have E := mass X c size
    change (∑ r ∈ C, Z r) = _ at E
    rw [E] at cmp
    omega
  obtain ⟨r,hr,high⟩ := good
  obtain ⟨u,hu,ur⟩ := mem_image.mp hr
  have pos : 0 < (F r).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,ur⟩⟩
  have numerical : 83 * (F r).card < 2 * Z r := by
    rw [add_mul] at high
    omega
  obtain ⟨pairs,cap⟩ := radius_cap X c size edges r
  have sub : F r ⊆ X.powersetCard 3 := filter_subset _ _
  refine ⟨r,?_,high,?_⟩
  · by_contra! sm
    exact (not_lt.mpr numerical.le) (small_family X (F r) sub pairs cap pos sm)
  · by_contra! tiny
    have b : ∀ x ∈ X, ((F r).filter (x ∈ ·)).card ≤ 13 := fun x hx =>
      Nat.le_of_lt_succ (tiny x hx)
    have t : Z r ≤ 3*13*(F r).card := low_energy X (F r) sub 13 b
    omega

end RadiusEnergy

/- From the strengthened incidence count to a single large radius class. -/

open Finset EuclideanGeometry Erdos827 OMA.DiskIncidences
open scoped Classical

namespace RadiusEnergy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R2.lean#L2453-L2551 (via LTS Wiki)
theorem concentrated {X : Finset ℝ²} (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (bad : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) :
    let D := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
    ∃ r : ℝ, let F := (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r)
             64 ≤ F.card ∧
             (18068580 + 1076*D)*F.card ≤ 435120*(∑ a ∈ X, (F.filter (a ∈ ·)).card^2) ∧
             ∃ a ∈ X, 14 ≤ (F.filter (a ∈ ·)).card := by
  intro D
  have hhyp := at_most_eighteen gp bad
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  let P := ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
    OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card
  have Meq : ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)).card =
      ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
    congr 1; apply filter_congr; intro Q hQ
    have qx := (mem_powersetCard.mp hQ).1
    have e : ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) =
        ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
      apply filter_congr; intro x hx
      obtain ⟨h1, h2⟩ := mem_product.mp hx
      obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
      obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
      rw [same x.1 (mem_powersetCard.mpr ⟨s1.trans qx, c1⟩) x.2 (mem_powersetCard.mpr ⟨s2.trans qx, c2⟩)]
    rw [e]
  have Ieq : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card) =
      ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card := by
    apply sum_congr rfl; intro a ha; congr 1; apply filter_congr; intro Q hQ
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
    have tri : ∀ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} → ∀ x y : ℝ²,
        x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → y ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²) → x ≠ y →
        ∀ r, (OnCircleOfRadius {a, x, y} r ↔ c {a, x, y} = r) := by
      intro b₁ b₂ b₃ b₄ hQe x y hx hy xy r
      rw [← hQe] at hx hy
      have ax : a ≠ x := fun e => notMem_erase a X (e ▸ QX hx)
      have ay : a ≠ y := fun e => notMem_erase a X (e ▸ QX hy)
      have T3 : ({a, x, y} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩
      have TX : ({a, x, y} : Finset ℝ²) ⊆ X := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha
        · exact erase_subset a X (QX hx)
        · exact erase_subset a X (QX hy)
      exact (track _ TX T3 r).symm
    constructor
    · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
      exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mp h1,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mp h2,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mp h3,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mp h4⟩
    · rintro ⟨r, b₁, b₂, b₃, b₄, hQe, h1, h2, h3, h4⟩
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ Q4)
      exact ⟨r, b₁, b₂, b₃, b₄, hQe, (tri _ _ _ _ hQe _ _ (by simp) (by simp) d12 r).mpr h1,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d23 r).mpr h2,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d34 r).mpr h3,
        (tri _ _ _ _ hQe _ _ (by simp) (by simp) d14.symm r).mpr h4⟩
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) =
      ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    apply sum_congr rfl; intro B _; congr 2; apply filter_congr; intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  have hPM : P ≤ ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card :=
    Meq ▸ fan_le_M X gp
  have hIP : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card) ≤ 14 * P :=
    Ieq ▸ fan_incidences_le_14P X gp hhyp
  rcases radius_energy X c size cap P hPM hIP with
      ⟨Y, yx, sy, injective⟩ | hS
  · exfalso
    apply bad
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)
  · have hs : 16763220 + 1076 * D ≤ 56 *
      (∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun q => c q = c g)).card - 1)) := by
      rw [← defeq] at hS
      exact hS
    obtain ⟨r,high⟩ := high_level X c size cap D hs
    refine ⟨r,?_⟩
    have eq : (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r) =
        (X.powersetCard 3).filter (fun T => c T = r) := by
      apply filter_congr
      intro T hT
      obtain ⟨tx,t3⟩ := mem_powersetCard.mp hT
      exact (track T tx t3 r).symm
    rw [eq]
    exact high

end RadiusEnergy

/- Extremal families and restrictions on the three degrees at a triangle. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace RadiusEnergy

variable {α : Type*} [DecidableEq α]

theorem best_family (X : Finset α) (R : Finset (Finset α)) (W : ℕ)
    (initial : ∃ G ⊆ R, G.Nonempty ∧ W*G.card ≤
      435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2)) :
    ∃ F ⊆ R, F.Nonempty ∧
      W*F.card ≤ 435120*(∑ x ∈ X, (F.filter (x ∈ ·)).card^2) ∧
      ∀ G ⊆ R, 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) + W*F.card ≤
      435120*(∑ x ∈ X, (F.filter (x ∈ ·)).card^2) + W*G.card := by
  let value (L : Finset (Finset α)) : ℤ :=
    ((435120*(∑ x ∈ X, (L.filter (x ∈ ·)).card^2) : ℕ) : ℤ) - ((W*L.card : ℕ) : ℤ)
  obtain ⟨K,kr,kn,ki⟩ := initial
  let fam := R.powerset.filter (fun L => L.Nonempty)
  have km : K ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr kr,kn⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image fam value ⟨K,km⟩
  obtain ⟨fr,ne⟩ := mem_filter.mp hF
  have le : W*F.card ≤ 435120*(∑ x ∈ X, (F.filter (x ∈ ·)).card^2) := by
    have a := maxF K km
    unfold value at a
    omega
  refine ⟨F,mem_powerset.mp fr,ne,le,?_⟩
  intro G gr
  rcases G.eq_empty_or_nonempty with rfl|ng
  · simpa using le
  · have a := maxF G (mem_filter.mpr ⟨mem_powerset.mpr gr,ng⟩)
    unfold value at a
    omega

theorem degree_remove (X T : Finset α) (F : Finset (Finset α))
    (h : T ∈ F) (sub : T ⊆ X) (tc : T.card = 3) :
    (∑ x ∈ X, ((F.erase T).filter (x ∈ ·)).card^2) +
    2*(∑ x ∈ T, (F.filter (x ∈ ·)).card) =
    (∑ x ∈ X, (F.filter (x ∈ ·)).card^2) + 3 := by
  have pt (x : α) (_ : x ∈ X) :
      ((F.erase T).filter (x ∈ ·)).card^2 + 2*(if x ∈ T then (F.filter (x ∈ ·)).card else 0) =
      (F.filter (x ∈ ·)).card^2 + (if x ∈ T then 1 else 0) := by
    rw [filter_erase]
    by_cases hx : x ∈ T
    · have mem : T ∈ F.filter (x ∈ ·) := mem_filter.mpr ⟨h,hx⟩
      have eq := card_erase_add_one mem
      rw [if_pos hx, if_pos hx, ← eq]
      ring
    · have non : T ∉ F.filter (x ∈ ·) := fun t => hx (mem_filter.mp t).2
      rw [erase_eq_of_notMem non,if_neg hx,if_neg hx]
  have a := sum_congr rfl pt
  have tx : X.filter (· ∈ T) = T := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => sub hx)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← card_filter,tx,tc] at a
  exact a

theorem degree_add (X T : Finset α) (F : Finset (Finset α))
    (h : T ∉ F) (sub : T ⊆ X) (tc : T.card = 3) :
    (∑ x ∈ X, ((insert T F).filter (x ∈ ·)).card^2) =
    (∑ x ∈ X, (F.filter (x ∈ ·)).card^2) + 2*(∑ x ∈ T, (F.filter (x ∈ ·)).card) + 3 := by
  have q := degree_remove X T (insert T F) (mem_insert_self ..) sub tc
  rw [erase_insert h] at q
  have pt (x : α) (hx : x ∈ T) :
      ((insert T F).filter (x ∈ ·)).card = (F.filter (x ∈ ·)).card + 1 := by
    rw [filter_insert, if_pos hx, card_insert_of_notMem]
    exact fun hu => h (mem_filter.mp hu).1
  rw [sum_congr rfl pt,sum_add_distrib,sum_const,smul_eq_mul,tc] at q
  omega

theorem gap (X : Finset α) (R F : Finset (Finset α)) (W : ℕ) (rs : R ⊆ X.powersetCard 3)
    (fr : F ⊆ R) (best : ∀ G ⊆ R, 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) + W*F.card ≤
      435120*(∑ x ∈ X, (F.filter (x ∈ ·)).card^2) + W*G.card) :
    (∀ T ∈ F, W + 1305360 ≤ 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card)) ∧
    (∀ T ∈ R, T ∉ F → 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card) + 1305360 ≤ W) := by
  constructor
  · intro T ht
    obtain ⟨sub,tc⟩ := mem_powersetCard.mp (rs (fr ht))
    have a := best (F.erase T) ((erase_subset T F).trans fr)
    have b := degree_remove X T F ht sub tc
    have e := congrArg (fun n => W*n) (card_erase_add_one ht)
    simp only [mul_add, mul_one] at e
    omega
  · intro T ht nh
    obtain ⟨sub,tc⟩ := mem_powersetCard.mp (rs ht)
    have a := best (insert T F) (insert_subset ht fr)
    rw [degree_add X T F nh sub tc,card_insert_of_notMem nh,mul_add W,mul_one] at a
    omega

end RadiusEnergy

/- Selecting the largest radius with the required degree sum. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace RadiusEnergy

theorem geometric_caps {X : Finset ℝ²} (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (r : ℝ) (F : Finset (Finset ℝ²)) (fr : F ⊆ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r)) :
    (∀ a ∈ X, ∀ b ∈ X, a ≠ b → (F.filter (fun T => a ∈ T ∧ b ∈ T)).card ≤ 2) ∧
    (∀ x ∈ X, (F.filter (x ∈ ·)).card ≤ 36) := by
  obtain ⟨c,track,cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have f : F ⊆ (X.powersetCard 3).filter (fun T => c T = r) := by
    intro T h
    obtain ⟨xt,rr⟩ := mem_filter.mp (fr h)
    obtain ⟨tx,t3⟩ := mem_powersetCard.mp xt
    exact mem_filter.mpr ⟨xt,(track _ tx t3 r).mpr rr⟩
  obtain ⟨p,q⟩ := radius_cap X c size cap r
  constructor
  · intro a ha b hb ab
    exact le_trans (card_le_card (filter_subset_filter _ f)) (p a ha b hb ab)
  · intro x hx
    exact le_trans (card_le_card (filter_subset_filter _ f)) (q x hx)

theorem big_family {X : Finset ℝ²} (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (r : ℝ) (F : Finset (Finset ℝ²)) (fr : F ⊆ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r))
    (W : ℕ) (w : 18068580 ≤ W) (pos : F.Nonempty)
    (high : W*F.card ≤ 435120*(∑ a ∈ X, (F.filter (a ∈ ·)).card^2)) :
    64 ≤ F.card ∧
      W*F.card ≤ 435120*(∑ a ∈ X, (F.filter (a ∈ ·)).card^2) ∧
      (∃ a ∈ X, 14 ≤ (F.filter (a ∈ ·)).card) := by
  obtain ⟨pairs,cap⟩ := geometric_caps size gp r F fr
  have sub : F ⊆ X.powersetCard 3 := fr.trans (filter_subset _ _)
  have gt := card_pos.mpr pos
  have level := (Nat.mul_le_mul_right F.card w).trans high
  refine ⟨?_,high,?_⟩
  · by_contra! sm
    have low := small_family X F sub pairs cap gt sm
    omega
  · by_contra! tiny
    have b : ∀ x ∈ X, (F.filter (x ∈ ·)).card ≤ 13 := fun x hx =>
      Nat.le_of_lt_succ (tiny x hx)
    have cm := low_energy X F sub 13 b
    omega

theorem optimal {X : Finset ℝ²} (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (bad : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) :
    let D := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
    let W := 18068580 + 1076*D
    ∃ r : ℝ, let R := (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r)
             (∃ F ⊆ R, (64 ≤ F.card ∧
      W*F.card ≤ 435120*(∑ a ∈ X, (F.filter (a ∈ ·)).card^2) ∧
      (∃ a ∈ X, 14 ≤ (F.filter (a ∈ ·)).card)) ∧
               (∀ G ⊆ R, 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) + W*F.card ≤
      435120*(∑ x ∈ X, (F.filter (x ∈ ·)).card^2) + W*G.card) ∧
               (∀ T ∈ F, W + 1305360 ≤ 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card)) ∧
    (∀ T ∈ R, T ∉ F → 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card) + 1305360 ≤ W)) ∧
             (∀ s : ℝ, r < s → ∀ G ⊆ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T s),
      G.Nonempty → 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) < W*G.card) := by
  intro D W
  obtain ⟨c,track,_⟩ := Erdos827RefinedGeo.radius_coloring X gp
  let Good : ℝ → Prop := fun s =>
    ∃ G ⊆ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T s),
      G.Nonempty ∧ W*G.card ≤ 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2)
  let L := ((X.powersetCard 3).image c).filter Good
  have mem (s : ℝ) (hs : Good s) : s ∈ L := by
    refine mem_filter.mpr ⟨?_,hs⟩
    obtain ⟨G,g,⟨T,ht⟩,_⟩ := hs
    obtain ⟨h,rr⟩ := mem_filter.mp (g ht)
    obtain ⟨tx,t3⟩ := mem_powersetCard.mp h
    exact mem_image.mpr ⟨T,h,(track _ tx t3 s).mpr rr⟩
  have ne : L.Nonempty := by
    obtain ⟨r,large,score,_⟩ := concentrated size gp bad
    refine ⟨r,mem r ⟨_,Subset.refl _,card_pos.mp ?_,score⟩⟩
    exact lt_of_lt_of_le (by decide : 0 < 64) large
  obtain ⟨r,rL,mx⟩ := exists_max_image L id ne
  let R := (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r)
  obtain ⟨F,fr,fnn,score,opt⟩ := best_family X R W (mem_filter.mp rL).2
  refine ⟨r,⟨F,fr,big_family size gp r F fr W (by unfold W;omega) fnn score,opt,
    gap X R F W (filter_subset _ _) fr opt⟩,?_⟩
  intro s big G gs gn
  by_contra! hh
  exact (not_le.mpr big) (mx s (mem s ⟨G,gs,gn,hh⟩))

end RadiusEnergy

/- Circumdisks of adjacent local maximum triangles in a finite set of odd size. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace CircumdiskOrder

private theorem line_projection (b₀ b₁ x₀ x₁ u₀ u₁ v₀ v₁ : ℝ)
    (hu : b₀ * u₀ + b₁ * u₁ = 0) (hv : b₀ * v₀ + b₁ * v₁ = 0) :
    (x₀ * u₀ + x₁ * u₁) * (x₀ * v₀ + x₁ * v₁) * (b₀^2 + b₁^2) =
      (x₀ * b₁ - x₁ * b₀)^2 * (u₀ * v₀ + u₁ * v₁) := by
  linear_combination
    ((x₀*b₀+x₁*b₁)*(x₀*v₀+x₁*v₁) - (x₀^2+x₁^2)*(b₀*v₀+b₁*v₁))*hu +
    (x₀*b₀+x₁*b₁)*(x₀*u₀+x₁*u₁)*hv

theorem sq_plane (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0)^2 + (a 1 - b 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem perpendicular (a b e c : ℝ²)
    (he : dist a e = dist b e) (hc : dist a c = dist b c) :
    (b 0 - a 0) * (e 0 - c 0) + (b 1 - a 1) * (e 1 - c 1) = 0 := by
  have p := congrArg (fun z : ℝ => z^2) he
  have q := congrArg (fun z : ℝ => z^2) hc
  simp only [sq_plane] at p q
  linear_combination p / 2 - q / 2

private theorem pow_diff (a p e c : ℝ²) (he : dist a e = dist p e) :
    dist p c^2 - dist a c^2 =
      2 * ((p 0 - a 0) * (e 0 - c 0) + (p 1 - a 1) * (e 1 - c 1)) := by
  have t := congrArg (fun z : ℝ => z^2) he
  simp only [sq_plane] at t ⊢
  linear_combination -t

theorem paired_power {a b p e c d : ℝ²} {r s : ℝ}
    (hc : dist a c = r) (hc' : dist b c = r)
    (hd : dist a d = r) (hd' : dist b d = r) (sum : a + b = c + d)
    (he : dist a e = s) (he' : dist b e = s) (hp : dist p e = s) :
    (dist p c^2 - r^2) * (dist p d^2 - r^2) * dist a b^2 =
      4 * ((p 0 - a 0) * (b 1 - a 1) - (p 1 - a 1) * (b 0 - a 0))^2 * (s^2 - r^2) := by
  have be := he.trans he'.symm
  have proj := line_projection _ _ (p 0 - a 0) (p 1 - a 1) _ _ _ _
    (perpendicular a b e c be (hc.trans hc'.symm))
    (perpendicular a b e d be (hd.trans hd'.symm))
  have ce : (e 0 - c 0) * (e 0 - d 0) + (e 1 - c 1) * (e 1 - d 1) = s^2 - r^2 := by
    have dx : d = a + b - c := by rw [sum]; abel
    subst d
    have b1 := perpendicular a b e c be (hc.trans hc'.symm)
    rw [← he, ← hc, sq_plane, sq_plane]
    change (e 0 - c 0) * (e 0 - (a 0 + b 0 - c 0)) +
      (e 1 - c 1) * (e 1 - (a 1 + b 1 - c 1)) = _
    linear_combination -b1
  have pc := pow_diff a p e c (he.trans hp.symm)
  have pd := pow_diff a p e d (he.trans hp.symm)
  rw [hc] at pc
  rw [hd] at pd
  rw [ce] at proj
  rw [pc, pd, dist_comm a b, sq_plane b a]
  linear_combination 4 * proj

end CircumdiskOrder

/- Radius comparison along two circles on the same chord. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace CircumdiskOrder

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean#L18-L22 (via LTS Wiki)
theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.lean#L33-L53 (via LTS Wiki)
theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

variable {X : Finset ℝ²} {a b p q w c d : ℝ²} {r : ℝ}

theorem outside_triple (nf : NoFourConcyclic (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hw : w ∈ X)
    (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p) (aw : a ≠ w) (bw : b ≠ w) (pw : p ≠ w)
    (hac : dist a c = r) (hbc : dist b c = r) (hpc : dist p c = r) :
    dist w c ≠ r := by
  intro hwc
  apply nf (↑({a,b,p,w} : Finset ℝ²) : Set ℝ²)
  · intro z hz
    simp only [mem_coe, mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  · rw [Set.ncard_coe_finset]
    simp [ab, ap, bp, aw, bw, pw]
  · refine ⟨c,r,?_⟩
    intro z hz
    simp only [mem_coe, mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption

theorem separate {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (nx : x ≠ t) (ny : y ≠ t) (hp : (x^2-t^2)*(y^2-t^2) ≤ 0) :
    x < t ↔ ¬ y < t := by
  constructor
  · intro h k
    exact (not_lt.mpr hp) (mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith))
  · intro h
    by_contra h'
    have a := lt_of_le_of_ne (le_of_not_gt h') (Ne.symm nx)
    have b := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ny)
    exact (not_lt.mpr hp) (mul_pos (by nlinarith) (by nlinarith))

theorem max_opposite
    (top : ∀ z ∈ X, a ≠ z → b ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,b,z} s)
    (_ha : a ∈ X) (_hb : b ∈ X) (hw : w ∈ X) (ab : a ≠ b) (aw : a ≠ w) (bw : b ≠ w)
    (hac : dist a c = r) (hbc : dist b c = r)
    (had : dist a d = r) (hbd : dist b d = r) (sum : a + b = c + d)
    (wc : dist w c ≠ r) (wd : dist w d ≠ r) :
    dist w c < r ↔ ¬ dist w d < r := by
  obtain ⟨s, le, e, he⟩ := top w hw aw bw
  have ae := he a (by simp)
  have be := he b (by simp)
  have we := he w (by simp)
  have ht := paired_power hac hbc had hbd sum ae be we
  have sr : 0 ≤ s := ae ▸ dist_nonneg
  have sq : s^2 - r^2 ≤ 0 := by nlinarith
  apply separate dist_nonneg dist_nonneg (sr.trans le) wc wd
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos (dist_pos.mpr ab))
  rw [ht]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) sq

theorem outsider
    (nf : NoFourConcyclic (X : Set ℝ²))
    (top : ∀ z ∈ X, a ≠ z → b ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,b,z} s)
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    (ab : a ≠ b) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) (pq : p ≠ q)
    (ac : dist a c = r) (bc : dist b c = r) (pc : dist p c = r)
    (ad : dist a d = r) (bd : dist b d = r) (qd : dist q d = r)
    (hw : w ∈ X) (aw : a ≠ w) (bw : b ≠ w) (pw : p ≠ w) (qw : q ≠ w) :
    dist w c < r ↔ ¬ dist w d < r := by
  have cd : c ≠ d := by
    intro eq
    subst d
    exact outside_triple nf ha hb hp hq ab ap bp aq bq pq ac bc pc qd
  apply max_opposite top ha hb hw ab aw bw ac bc ad bd (chord_sum ab cd ac ad bc bd)
  · exact outside_triple nf ha hb hp hw ab ap bp aw bw pw ac bc pc
  · exact outside_triple nf ha hb hq hw ab aq bq aw bw qw ad bd qd

end CircumdiskOrder

/- Interior sites opposite each common chord for the maximum radius. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace CircumdiskOrder

variable {X : Finset ℝ²} {a b p q w c d : ℝ²} {r : ℝ}

theorem no_third {u : ℝ²}
    (nf : NoFourConcyclic (X : Set ℝ²))
    (mab : ∀ z ∈ X, a ≠ z → b ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,b,z} s)
    (boundAP : ∀ z ∈ X, a ≠ z → p ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,p,z} s)
    (maq : ∀ z ∈ X, a ≠ z → q ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,q,z} s)
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    (ab : a ≠ b) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) (pq : p ≠ q)
    (ac : dist a c = r) (bc : dist b c = r) (pc : dist p c = r)
    (ad : dist a d = r) (bd : dist b d = r) (qd : dist q d = r)
    (hw : w ∈ X) (aw : a ≠ w) (bw : b ≠ w) (pw : p ≠ w) (qw : q ≠ w)
    (au : dist a u = r) (pu : dist p u = r) (qu : dist q u = r) : False := by
  have h := outsider nf mab ha hb hp hq ab ap aq bp bq pq ac bc pc ad bd qd hw aw bw pw qw
  have f := outsider nf boundAP ha hp hb hq ap ab aq bp.symm pq bq ac pc bc au pu qu hw aw pw bw qw
  have g := outsider nf maq ha hq hb hp aq ab ap bq.symm pq.symm bp ad qd bd au qu pu hw aw qw bw pw
  tauto

theorem tip_agreement
    (nf : NoFourConcyclic (X : Set ℝ²))
    (mab : ∀ z ∈ X, a ≠ z → b ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,b,z} s)
    (boundAP : ∀ z ∈ X, a ≠ z → p ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,p,z} s)
    (maq : ∀ z ∈ X, a ≠ z → q ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,q,z} s)
    (mbq : ∀ z ∈ X, b ≠ z → q ≠ z → ∃ s ≤ r, OnCircleOfRadius {b,q,z} s)
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    (ab : a ≠ b) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) (pq : p ≠ q)
    (ac : dist a c = r) (bc : dist b c = r) (pc : dist p c = r)
    (ad : dist a d = r) (bd : dist b d = r) (qd : dist q d = r)
    (hw : w ∈ X) (aw : a ≠ w) (bw : b ≠ w) (pw : p ≠ w) (qw : q ≠ w) :
    dist q c < r ↔ dist p d < r := by
  have qc := outside_triple nf ha hb hp hq ab ap bp aq bq pq ac bc pc
  have pd := outside_triple nf ha hb hq hp ab aq bq ap bp pq.symm ad bd qd
  have cd : c ≠ d := fun he => qc (he.symm ▸ qd)
  have sm := chord_sum ab cd ac ad bc bd
  let u := a + p - c
  let v := b + q - d
  have au : dist a u = r := by
    dsimp [u]
    rw [dist_comm, reflected_dist, dist_comm, pc]
  have pu : dist p u = r := by
    dsimp [u]
    rw [dist_comm, add_comm a p, reflected_dist, dist_comm, ac]
  have bv : dist b v = r := by
    dsimp [v]
    rw [dist_comm, reflected_dist, dist_comm, qd]
  have qv : dist q v = r := by
    dsimp [v]
    rw [dist_comm, add_comm b q, reflected_dist, dist_comm, bd]
  have eq : dist q u = dist p v := by
    rw [dist_comm p v, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [u,v]
    have re : d = a+b-c := by rw [sm]; abel
    rw [re]
    abel
  have qu : dist q u ≠ r :=
    no_third nf mab boundAP maq ha hb hp hq ab ap aq bp bq pq ac bc pc ad bd qd hw aw bw pw qw au pu
  have pv : dist p v ≠ r := by rw [← eq]; exact qu
  have f := max_opposite boundAP ha hp hq ap aq pq ac pc au pu
    (by dsimp [u]; abel) qc qu
  have g := max_opposite mbq hb hq hp bq bp pq.symm bd qd bv qv
    (by dsimp [v]; abel) pd pv
  rw [eq] at f
  exact f.trans g.symm

end CircumdiskOrder

/- An exact count of interior sites for neighboring maximum circles. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace CircumdiskOrder

variable {X : Finset ℝ²} {a b p q w c d : ℝ²} {r : ℝ}

private theorem filter_size {α : Type*} [DecidableEq α] (Z Y : Finset α) (h : Y ⊆ Z) :
    ∑ x ∈ Z, (if x ∈ Y then 1 else 0 : ℕ) = Y.card := by
  rw [← card_filter]
  congr 1
  ext y
  simp only [mem_filter]
  exact and_iff_right_of_imp (fun hy => h hy)

theorem adjacent_count
    (nf : NoFourConcyclic (X : Set ℝ²))
    (mab : ∀ z ∈ X, a ≠ z → b ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,b,z} s)
    (boundAP : ∀ z ∈ X, a ≠ z → p ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,p,z} s)
    (maq : ∀ z ∈ X, a ≠ z → q ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,q,z} s)
    (mbq : ∀ z ∈ X, b ≠ z → q ≠ z → ∃ s ≤ r, OnCircleOfRadius {b,q,z} s)
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    (ab : a ≠ b) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) (pq : p ≠ q)
    (ac : dist a c = r) (bc : dist b c = r) (pc : dist p c = r)
    (ad : dist a d = r) (bd : dist b d = r) (qd : dist q d = r)
    (size : 5 ≤ X.card) :
    (X.filter (fun z => dist z c < r)).card + (X.filter (fun z => dist z d < r)).card + 4 =
      X.card + if dist q c < r then 2 else 0 := by
  let Q : Finset ℝ² := {a,b,p,q}
  have four : Q.card = 4 := by simp [Q, ab, ap, aq, bp, bq, pq]
  have sub : Q ⊆ X := insert_subset ha (insert_subset hb
    (insert_subset hp (singleton_subset_iff.mpr hq)))
  obtain ⟨w,hw,wq⟩ := exists_mem_notMem_of_card_lt_card (show Q.card < X.card by omega)
  simp only [Q, mem_insert, mem_singleton, not_or] at wq
  obtain ⟨wa,wb,wp,wq⟩ := wq
  have tips := tip_agreement nf mab boundAP maq mbq ha hb hp hq ab ap aq bp bq pq ac bc pc ad bd qd
    hw (Ne.symm wa) (Ne.symm wb) (Ne.symm wp) (Ne.symm wq)
  have point (z : ℝ²) (hz : z ∈ X) :
      (if dist z c < r then 1 else 0 : ℕ) + (if dist z d < r then 1 else 0) +
      (if z ∈ Q then 1 else 0) =
      1 + (if dist q c < r then if z ∈ ({p,q} : Finset ℝ²) then 1 else 0 else 0) := by
    by_cases h : z ∈ Q
    · rw [if_pos h]
      simp only [Q, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · simp [ac, ad, ap, aq]
      · simp [bc, bd, bp, bq]
      · simp [pc, tips, add_comm]
      · simp [qd, add_comm]
    · rw [if_neg h]
      simp only [Q, mem_insert, mem_singleton, not_or] at h
      obtain ⟨za,zb,zp,zq⟩ := h
      have f := outsider nf mab ha hb hp hq ab ap aq bp bq pq ac bc pc ad bd qd hz
        (Ne.symm za) (Ne.symm zb) (Ne.symm zp) (Ne.symm zq)
      by_cases hh : dist z d < r <;> simp [f, hh, zp, zq]
  have mass := sum_congr (rfl : X = X) point
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, filter_size X Q sub, four,
    ← card_filter, ← card_filter, sum_const, smul_eq_mul, mul_one] at mass
  have ss : ({p,q} : Finset ℝ²) ⊆ X := insert_subset hp (singleton_subset_iff.mpr hq)
  by_cases h : dist q c < r
  · simp only [if_pos h, filter_size X {p,q} ss, card_pair pq] at mass ⊢
    exact mass
  · simp only [if_neg h, sum_const_zero] at mass ⊢
    exact mass

theorem adjacent_parity
    (nf : NoFourConcyclic (X : Set ℝ²))
    (mab : ∀ z ∈ X, a ≠ z → b ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,b,z} s)
    (boundAP : ∀ z ∈ X, a ≠ z → p ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,p,z} s)
    (maq : ∀ z ∈ X, a ≠ z → q ≠ z → ∃ s ≤ r, OnCircleOfRadius {a,q,z} s)
    (mbq : ∀ z ∈ X, b ≠ z → q ≠ z → ∃ s ≤ r, OnCircleOfRadius {b,q,z} s)
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hq : q ∈ X)
    (ab : a ≠ b) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) (pq : p ≠ q)
    (ac : dist a c = r) (bc : dist b c = r) (pc : dist p c = r)
    (ad : dist a d = r) (bd : dist b d = r) (qd : dist q d = r)
    (size : 5 ≤ X.card) (odd : Odd X.card) :
    ((X.filter (fun z => dist z c < r)).card % 2) ≠
    ((X.filter (fun z => dist z d < r)).card % 2) := by
  have eq := adjacent_count nf mab boundAP maq mbq ha hb hp hq ab ap aq bp bq pq ac bc pc ad bd qd size
  obtain ⟨m,hm⟩ := odd
  split at eq <;> omega

end CircumdiskOrder

/- The maximum radius triangles have a coloring by disk parity. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace CircumdiskOrder

variable {X : Finset ℝ²} {a b p q w c d : ℝ²} {r : ℝ}

private theorem last_point {T : Finset ℝ²} (ht : T ⊆ X) (card : T.card = 3)
    (ab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) :
    ∃ p ∈ X, a ≠ p ∧ b ≠ p ∧ T = {a,b,p} := by
  have two : ({a,b} : Finset ℝ²).card = 2 := card_pair ab
  obtain ⟨p,hp,pab⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset ℝ²).card < T.card by omega)
  simp only [mem_insert, mem_singleton, not_or] at pab
  have ap : a ≠ p := Ne.symm pab.1
  have bp : b ≠ p := Ne.symm pab.2
  refine ⟨p, ht hp, ap, bp, ?_⟩
  exact (eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hp)))
    (by simp [card, ab, ap, bp])).symm

theorem two_colors
    (nf : NoFourConcyclic (X : Set ℝ²))
    (r : ℝ)
    (size : 5 ≤ X.card) (odd : Odd X.card) :
    ∃ χ : Finset ℝ² → Fin 2, ∀ T ⊆ X, ∀ U ⊆ X,
      T.card = 3 → U.card = 3 → (T ∩ U).card = 2 →
      OnCircleOfRadius T r → OnCircleOfRadius U r →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ w ∈ X, x ≠ w → y ≠ w →
          ∃ s ≤ r, OnCircleOfRadius {x,y,w} s) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ w ∈ X, x ≠ w → y ≠ w →
          ∃ s ≤ r, OnCircleOfRadius {x,y,w} s) → χ T ≠ χ U := by
  let centre : Finset ℝ² → ℝ² := fun T =>
    if h : OnCircleOfRadius T r then Classical.choose h else 0
  have tracked : ∀ T, OnCircleOfRadius T r → ∀ z ∈ T, dist z (centre T) = r := by
    intro T h
    dsimp [centre]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let χ : Finset ℝ² → Fin 2 := fun T =>
    ⟨(X.filter (fun z => dist z (centre T) < r)).card % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨χ, ?_⟩
  intro T ht U hu tc uc co ct cu topT topU
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp co
  have ha : a ∈ T ∩ U := by rw [eq]; simp
  have hb : b ∈ T ∩ U := by rw [eq]; simp
  obtain ⟨at1,at2⟩ := mem_inter.mp ha
  obtain ⟨bt1,bt2⟩ := mem_inter.mp hb
  obtain ⟨p,hp,ap,bp,tp⟩ := last_point ht tc ab at1 bt1
  obtain ⟨q,hq,aq,bq,uq⟩ := last_point hu uc ab at2 bt2
  have pq : p ≠ q := by
    intro h
    have k : T = U := by rw [tp,uq,h]
    rw [k, inter_self, uc] at co
    contradiction
  have hit := adjacent_parity nf
    (topT a at1 b bt1 ab) (topT a at1 p (by rw [tp];simp) ap)
    (topU a at2 q (by rw [uq];simp) aq) (topU b bt2 q (by rw [uq];simp) bq)
    (ht at1) (ht bt1) hp hq ab ap aq bp bq pq
    (tracked T ct a at1) (tracked T ct b bt1) (tracked T ct p (by rw [tp];simp))
    (tracked U cu a at2) (tracked U cu b bt2) (tracked U cu q (by rw [uq];simp))
    size odd
  exact fun he => hit (congrArg Fin.val he)

end CircumdiskOrder

/- Every parity violation has a neighboring triangle of larger radius. -/

open Finset EuclideanGeometry Erdos827
open scoped Classical

namespace RadiusEnergy

theorem violation {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (r : ℝ)
    (T : Finset ℝ²) (hT : T ∈ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r))
    (bad : ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ w ∈ X, x ≠ w → y ≠ w →
          ∃ s ≤ r, OnCircleOfRadius {x,y,w} s)) :
    ∃ V ∈ X.powersetCard 3, (V ∩ T).card = 2 ∧ ∃ s > r, OnCircleOfRadius V s := by
  obtain ⟨c,track,_⟩ := Erdos827RefinedGeo.radius_coloring X gp
  obtain ⟨tt,ct⟩ := mem_filter.mp hT
  obtain ⟨tx,t3⟩ := mem_powersetCard.mp tt
  push Not at bad
  obtain ⟨x,hx,y,hy,xy,w,hw,xw,yw,no⟩ := bad
  let V : Finset ℝ² := {x,y,w}
  have vx : V ⊆ X :=
    insert_subset (tx hx) (insert_subset (tx hy) (singleton_subset_iff.mpr hw))
  have v3 : V.card = 3 := by simp [V,xy,xw,yw]
  have cv := (track V vx v3 (c V)).mp rfl
  have vr : r < c V := lt_of_not_ge (fun le => no (c V) le cv)
  refine ⟨V,mem_powersetCard.mpr ⟨vx,v3⟩,?_,c V,vr,cv⟩
  have included : ({x,y} : Finset ℝ²) ⊆ V ∩ T :=
    subset_inter (by simp [V,insert_subset_iff]) (insert_subset hx (singleton_subset_iff.mpr hy))
  have lo := card_le_card included
  rw [card_pair xy] at lo
  have lt : ¬ 3 ≤ (V ∩ T).card := by
    intro hi
    have f : V ∩ T = V := eq_of_subset_of_card_le inter_subset_left (by omega)
    have g : V ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    have e : V = T := f.symm.trans g
    exact vr.ne' (by rw [e];exact (track T tx t3 r).mpr ct)
  omega

theorem edge_alternative {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) (size : X.card = 37)
    (r : ℝ) (F : Finset (Finset ℝ²)) (fr : F ⊆ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r)) :
    ∃ χ : Finset ℝ² → Fin 2, ∀ T ∈ F, ∀ U ∈ F, (T ∩ U).card = 2 → χ T = χ U →
      ∃ V ∈ X.powersetCard 3, ((V ∩ T).card = 2 ∨ (V ∩ U).card = 2) ∧
        ∃ s > r, OnCircleOfRadius V s := by
  obtain ⟨χ,hχ⟩ := CircumdiskOrder.two_colors gp.2 r (by omega) (by rw [size]; decide)
  refine ⟨χ,?_⟩
  intro T ht U hu share same
  obtain ⟨t,c⟩ := mem_filter.mp (fr ht)
  obtain ⟨u,d⟩ := mem_filter.mp (fr hu)
  obtain ⟨tx,t3⟩ := mem_powersetCard.mp t
  obtain ⟨ux,u3⟩ := mem_powersetCard.mp u
  by_cases p : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ w ∈ X, x ≠ w → y ≠ w →
          ∃ s ≤ r, OnCircleOfRadius {x,y,w} s
  · have no := fun h => hχ T tx U ux t3 u3 share c d p h same
    obtain ⟨V,v,e,l⟩ := violation gp r U (fr hu) no
    exact ⟨V,v,Or.inr e,l⟩
  · obtain ⟨V,v,e,l⟩ := violation gp r T (fr ht) p
    exact ⟨V,v,Or.inl e,l⟩

end RadiusEnergy

/- The two remaining geometric cases. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R1
open Finset Erdos827 EuclideanGeometry
open scoped Classical

/-- A family whose two parts each contain at most one triangle through each edge. -/
def H1 : Prop :=
    ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    let D := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
    let W := 18068580 + 1076*D
    ∀ r : ℝ, let R := (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r)
             ∀ F ⊆ R, (64 ≤ F.card ∧
      W*F.card ≤ 435120*(∑ a ∈ X, (F.filter (a ∈ ·)).card^2) ∧
      (∃ a ∈ X, 14 ≤ (F.filter (a ∈ ·)).card)) →
      (∀ G ⊆ R, 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) + W*F.card ≤
      435120*(∑ x ∈ X, (F.filter (x ∈ ·)).card^2) + W*G.card) →
      ((∀ T ∈ F, W + 1305360 ≤ 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card)) ∧
    (∀ T ∈ R, T ∉ F → 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card) + 1305360 ≤ W)) →
      (∀ s : ℝ, r < s → ∀ G ⊆ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T s),
      G.Nonempty → 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) < W*G.card) →
      (∃ χ : Finset ℝ² → Fin 2, ∀ T ∈ F, ∀ U ∈ F, (T ∩ U).card = 2 → χ T ≠ χ U) →
      ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- For any failure of the interior count coloring, at least one of the two adjacent
triangles shares an edge with a triangle of strictly larger radius. Every such larger
level has a strict bound on the squared degrees of all of its subfamilies. -/
def H2 : Prop :=
    ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    let D := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
    let W := 18068580 + 1076*D
    ∀ r : ℝ, let R := (X.powersetCard 3).filter (fun T => OnCircleOfRadius T r)
             ∀ F ⊆ R, (64 ≤ F.card ∧
      W*F.card ≤ 435120*(∑ a ∈ X, (F.filter (a ∈ ·)).card^2) ∧
      (∃ a ∈ X, 14 ≤ (F.filter (a ∈ ·)).card)) →
      (∀ G ⊆ R, 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) + W*F.card ≤
      435120*(∑ x ∈ X, (F.filter (x ∈ ·)).card^2) + W*G.card) →
      ((∀ T ∈ F, W + 1305360 ≤ 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card)) ∧
    (∀ T ∈ R, T ∉ F → 870240*(∑ x ∈ T, (F.filter (x ∈ ·)).card) + 1305360 ≤ W)) →
      (∀ s : ℝ, r < s → ∀ G ⊆ (X.powersetCard 3).filter (fun T => OnCircleOfRadius T s),
      G.Nonempty → 435120*(∑ x ∈ X, (G.filter (x ∈ ·)).card^2) < W*G.card) →
      (¬ ∃ χ : Finset ℝ² → Fin 2, ∀ T ∈ F, ∀ U ∈ F, (T ∩ U).card = 2 → χ T ≠ χ U) →
      (∃ χ : Finset ℝ² → Fin 2, ∀ T ∈ F, ∀ U ∈ F, (T ∩ U).card = 2 → χ T = χ U →
      ∃ V ∈ X.powersetCard 3, ((V ∩ T).card = 2 ∨ (V ∩ U).card = 2) ∧
        ∃ s > r, OnCircleOfRadius V s) →
      ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H2 := by
  intro h₁ h₂ X size gp _ _ _ _ _ _
  by_contra bad
  obtain ⟨r,⟨F,fr,large,optimal,inside,outside⟩,strict⟩ := RadiusEnergy.optimal size gp bad
  by_cases h : ∃ χ : Finset ℝ² → Fin 2, ∀ T ∈ F, ∀ U ∈ F, (T ∩ U).card = 2 → χ T ≠ χ U
  · exact bad (h₁ X size gp r F fr large optimal ⟨inside,outside⟩ strict h)
  · exact bad (h₂ X size gp r F fr large optimal ⟨inside,outside⟩ strict h
      (RadiusEnergy.edge_alternative gp size r F fr))

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R1
