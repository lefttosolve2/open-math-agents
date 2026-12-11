import OMAStatements.S_mo_404473
import Mathlib

-- Problem: mo-404473
-- Upstream: https://mathoverflow.net/questions/404473
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_404473
open OMA.S_mo_404473

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem hanti (G : Pieces V) (δ : ℤ) : Antitone (homological G δ) := by
  intro a b hab
  apply iSup_le fun h => iSup_le fun hh => ?_
  exact le_iSup_of_le h (le_iSup_of_le (hab.trans hh) le_rfl)

theorem q_eq (G : Pieces V) (δ q : ℤ) :
    quantum G δ q = homological G δ ((q - δ + 1) / 2) := by
  unfold quantum homological
  apply le_antisymm
  · apply iSup_le fun h => iSup_le fun hh => ?_
    exact le_iSup_of_le h (le_iSup_of_le (by omega) le_rfl)
  · apply iSup_le fun h => iSup_le fun hh => ?_
    exact le_iSup_of_le h (le_iSup_of_le (by omega) le_rfl)

theorem c_eq (G : Pieces V) (δ k : ℤ) :
    compressedQuantum G δ k = homological G δ (k - δ / 2) := by
  unfold compressedQuantum
  rw [q_eq]
  congr 1
  omega

theorem hfilt (G : Pieces V) (d : Differential V)
    (hd : ∀ δ h, G δ h ≤ (homological G (δ - 2) (h + 1)).comap d)
    (δ p : ℤ) : homological G δ p ≤ (homological G (δ - 2) (p + 1)).comap d := by
  apply iSup_le fun h => iSup_le fun hh => ?_
  exact (hd δ h).trans (Submodule.comap_mono (hanti G (δ - 2) (by omega)))

theorem page_qeven (G : Pieces V) (d : Differential V) (δ p s : ℤ) :
    page (quantum G) d δ (2*p+δ) (2*s) =
      page (homological G) d δ p (s+1) := by
  simp only [page, q_eq]
  congr 1 <;> (repeat' (first | omega | congr 1))

theorem page_qodd (G : Pieces V) (d : Differential V) (δ p s : ℤ) :
    page (quantum G) d δ (2*p+δ) (2*s-1) =
      page (homological G) d δ p (s+1) := by
  simp only [page, q_eq]
  congr 1 <;> (repeat' (first | omega | congr 1))

theorem page_c (G : Pieces V) (d : Differential V) (δ k s : ℤ) :
    page (compressedQuantum G) d δ k s =
      page (homological G) d δ (k-δ/2) (s+1) := by
  simp only [page, c_eq]
  congr 1 <;> (repeat' (first | omega | congr 1))

theorem page_desc (G : Pieces V) (d : Differential V)
    (hd : ∀ x, d (d x) = 0) (δ p r : ℤ) :
    PageData.Descends d (page G d δ p r) (page G d (δ-2) (p+r) r) := by
  simp only [PageData.Descends, page]
  constructor
  · intro x hx
    exact ⟨hx.2, by change d (d x) ∈ G (δ - 2 - 2) (p + r + r); rw [hd]; exact Submodule.zero_mem _⟩
  · apply sup_le
    · intro x hx
      change d x ∈ (page G d (δ - 2) (p+r) r).boundaries
      refine Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, d x, ?_, zero_add _⟩
      apply Submodule.mem_map.mpr
      refine ⟨x, ?_, rfl⟩
      convert hx using 1; ring_nf
    · intro x hx
      rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩
      change d (d y) ∈ (_ ⊔ _ : Submodule (ZMod 2) V)
      rw [hd]
      exact Submodule.zero_mem _

theorem same (d : Differential V) {A B A' B' : PageData V}
    (hA : A = A') (hB : B = B') (hd : PageData.Descends d A B) :
    PageData.SameDifferential d A B A' B' := by
  subst A'
  subst B'
  exact ⟨rfl, rfl, hd, hd, by simp [PageData.identify]⟩

theorem odd_bdy (G : Pieces V) (d : Differential V) (hd : ∀ x, d (d x) = 0)
    (δ q r : ℤ) (hq : (q-δ)%2 = 1) :
    (page (quantum G) d δ q r).boundaries = (page (quantum G) d δ q r).cycles := by
  have heq : quantum G δ (q+1) = quantum G δ q := by
    simp only [q_eq]
    congr 1
    omega
  simp only [page, heq]
  apply sup_eq_left.mpr
  intro x hx
  rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
  refine ⟨hy.2, ?_⟩
  change d (d y) ∈ quantum G (δ - 2) (q + r)
  rw [hd]
  exact Submodule.zero_mem _

theorem diff_zero (d : Differential V) {A B : PageData V}
    (hd : PageData.Descends d A B) (hb : B.boundaries = B.cycles) :
    PageData.differential hd = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective A.relations x
  change Submodule.Quotient.mk (p := B.relations) (⟨d y, hd.1 y.property⟩ : B.cycles) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change d y ∈ B.boundaries
  rw [hb]
  exact hd.1 y.property

theorem general : GeneralComparison := by
  intro V _ _ G d hd hg
  dsimp only
  refine ⟨⟨hanti G, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro δ p
    exact (hfilt G d hg δ p).trans (Submodule.comap_mono (hanti G _ (by omega)))
  · intro δ a b hab
    simp only [q_eq]
    exact hanti G δ (by omega)
  · intro δ q
    simp only [q_eq]
    exact (hfilt G d hg δ ((q-δ+1)/2)).trans (Submodule.comap_mono (hanti G _ (by omega)))
  · intro δ a b hab
    simp only [c_eq]
    exact hanti G δ (by omega)
  · intro δ k
    simp only [c_eq]
    exact (hfilt G d hg δ (k-δ/2)).trans (Submodule.comap_mono (hanti G _ (by omega)))
  · intro δ p s _hs
    have hdH := page_desc (homological G) d hd δ p (s+1)
    have hA := page_qeven G d δ p s
    have hB := page_qeven G d (δ-2) (p+s+1) s
    have hC := page_c G d δ (p+δ/2) s
    have hD := page_c G d (δ-2) (p+δ/2+s) s
    have hb : 2*(p+s+1)+(δ-2) = 2*p+δ+2*s := by ring
    rw [hb] at hB
    have hc : p+δ/2-δ/2=p := by ring
    have he : p+δ/2+s-(δ-2)/2=p+s+1 := by omega
    rw [hc] at hC
    rw [he] at hD
    have hdH' : PageData.Descends d (page (homological G) d δ p (s+1))
        (page (homological G) d (δ-2) (p+s+1) (s+1)) := by
      convert hdH using 2; ring
    refine ⟨same d hA.symm (hB.symm) hdH',
      (page_qodd G d δ p s).trans hA.symm, ?_, same d hC.symm hD.symm hdH'⟩
    have hdQ := page_desc (quantum G) d hd δ (2*p+δ) (2*s-1)
    exact ⟨hdQ, diff_zero d hdQ (odd_bdy G d hd _ _ _ (by omega))⟩
  · intro δ q r _hr hq
    exact odd_bdy G d hd δ q r hq

end OMA.Aux_mo_404473
namespace OMA.Aux_mo_404473
open OMA.S_mo_404473 OMA.S_mo_404473.TorusLink

def gen (i : Fin 64) (j : Fin 16) (hp : valid (i.val,j.val) = true) : Generator := ⟨(i,j),hp⟩
def xs : Fin 27 → Generator := ![gen 3 1 (by decide), gen 5 3 (by decide), gen 5 5 (by decide), gen 5 6 (by decide), gen 6 1 (by decide), gen 9 1 (by decide), gen 10 3 (by decide), gen 10 5 (by decide), gen 10 6 (by decide), gen 12 1 (by decide), gen 17 3 (by decide), gen 17 5 (by decide), gen 17 6 (by decide), gen 18 1 (by decide), gen 20 3 (by decide), gen 20 5 (by decide), gen 20 6 (by decide), gen 24 1 (by decide), gen 33 1 (by decide), gen 34 3 (by decide), gen 34 5 (by decide), gen 34 6 (by decide), gen 36 1 (by decide), gen 40 3 (by decide), gen 40 5 (by decide), gen 40 6 (by decide), gen 48 1 (by decide)]

def ys : Fin 26 → Generator := ![gen 7 3 (by decide), gen 11 3 (by decide), gen 13 3 (by decide), gen 14 3 (by decide), gen 19 3 (by decide), gen 21 7 (by decide), gen 21 11 (by decide), gen 21 13 (by decide), gen 21 14 (by decide), gen 22 3 (by decide), gen 25 3 (by decide), gen 26 3 (by decide), gen 28 3 (by decide), gen 35 3 (by decide), gen 37 3 (by decide), gen 38 3 (by decide), gen 41 3 (by decide), gen 42 7 (by decide), gen 42 11 (by decide), gen 42 13 (by decide), gen 42 14 (by decide), gen 44 3 (by decide), gen 49 3 (by decide), gen 50 3 (by decide), gen 52 3 (by decide), gen 56 3 (by decide)]

def zs : Fin 33 → Generator := ![gen 15 1 (by decide), gen 23 3 (by decide), gen 23 5 (by decide), gen 23 6 (by decide), gen 27 3 (by decide), gen 27 5 (by decide), gen 27 6 (by decide), gen 29 3 (by decide), gen 29 5 (by decide), gen 29 6 (by decide), gen 30 1 (by decide), gen 39 1 (by decide), gen 43 3 (by decide), gen 43 5 (by decide), gen 43 6 (by decide), gen 45 3 (by decide), gen 45 5 (by decide), gen 45 6 (by decide), gen 46 3 (by decide), gen 46 5 (by decide), gen 46 6 (by decide), gen 51 1 (by decide), gen 53 3 (by decide), gen 53 5 (by decide), gen 53 6 (by decide), gen 54 3 (by decide), gen 54 5 (by decide), gen 54 6 (by decide), gen 57 1 (by decide), gen 58 3 (by decide), gen 58 5 (by decide), gen 58 6 (by decide), gen 60 1 (by decide)]

def ws : Fin 48 → Generator := ![gen 7 1 (by decide), gen 7 2 (by decide), gen 11 1 (by decide), gen 11 2 (by decide), gen 13 1 (by decide), gen 13 2 (by decide), gen 14 1 (by decide), gen 14 2 (by decide), gen 19 1 (by decide), gen 19 2 (by decide), gen 21 3 (by decide), gen 21 5 (by decide), gen 21 6 (by decide), gen 21 9 (by decide), gen 21 10 (by decide), gen 21 12 (by decide), gen 22 1 (by decide), gen 22 2 (by decide), gen 25 1 (by decide), gen 25 2 (by decide), gen 26 1 (by decide), gen 26 2 (by decide), gen 28 1 (by decide), gen 28 2 (by decide), gen 35 1 (by decide), gen 35 2 (by decide), gen 37 1 (by decide), gen 37 2 (by decide), gen 38 1 (by decide), gen 38 2 (by decide), gen 41 1 (by decide), gen 41 2 (by decide), gen 42 3 (by decide), gen 42 5 (by decide), gen 42 6 (by decide), gen 42 9 (by decide), gen 42 10 (by decide), gen 42 12 (by decide), gen 44 1 (by decide), gen 44 2 (by decide), gen 49 1 (by decide), gen 49 2 (by decide), gen 50 1 (by decide), gen 50 2 (by decide), gen 52 1 (by decide), gen 52 2 (by decide), gen 56 1 (by decide), gen 56 2 (by decide)]

def us : Fin 12 → Generator := ![gen 1 1 (by decide), gen 1 2 (by decide), gen 2 1 (by decide), gen 2 2 (by decide), gen 4 1 (by decide), gen 4 2 (by decide), gen 8 1 (by decide), gen 8 2 (by decide), gen 16 1 (by decide), gen 16 2 (by decide), gen 32 1 (by decide), gen 32 2 (by decide)]

def D1 : Matrix (Fin 26) (Fin 27) (ZMod 2) := fun i j => if ((![23, 417, 556, 848, 11265, 17416, 66562, 34820, 69640, 106512, 134176, 139648, 180736, 3407873, 4456460, 6815760, 50593824, 8913024, 17301568, 17825920, 35651840, 54526464, 67377152, 69738496, 71401472, 109182976] : Fin 26 → ℕ) i).testBit j.val then 1 else 0
theorem D1check_0 : ∀ j : Fin 26, coefficient 1 (label (xs 0)) (label (ys j)) = D1 j 0 := by decide
theorem D1check_1 : ∀ j : Fin 26, coefficient 1 (label (xs 1)) (label (ys j)) = D1 j 1 := by decide
theorem D1check_2 : ∀ j : Fin 26, coefficient 1 (label (xs 2)) (label (ys j)) = D1 j 2 := by decide
theorem D1check_3 : ∀ j : Fin 26, coefficient 1 (label (xs 3)) (label (ys j)) = D1 j 3 := by decide
theorem D1check_4 : ∀ j : Fin 26, coefficient 1 (label (xs 4)) (label (ys j)) = D1 j 4 := by decide
theorem D1check_5 : ∀ j : Fin 26, coefficient 1 (label (xs 5)) (label (ys j)) = D1 j 5 := by decide
theorem D1check_6 : ∀ j : Fin 26, coefficient 1 (label (xs 6)) (label (ys j)) = D1 j 6 := by decide
theorem D1check_7 : ∀ j : Fin 26, coefficient 1 (label (xs 7)) (label (ys j)) = D1 j 7 := by decide
theorem D1check_8 : ∀ j : Fin 26, coefficient 1 (label (xs 8)) (label (ys j)) = D1 j 8 := by decide
theorem D1check_9 : ∀ j : Fin 26, coefficient 1 (label (xs 9)) (label (ys j)) = D1 j 9 := by decide
theorem D1check_10 : ∀ j : Fin 26, coefficient 1 (label (xs 10)) (label (ys j)) = D1 j 10 := by decide
theorem D1check_11 : ∀ j : Fin 26, coefficient 1 (label (xs 11)) (label (ys j)) = D1 j 11 := by decide
theorem D1check_12 : ∀ j : Fin 26, coefficient 1 (label (xs 12)) (label (ys j)) = D1 j 12 := by decide
theorem D1check_13 : ∀ j : Fin 26, coefficient 1 (label (xs 13)) (label (ys j)) = D1 j 13 := by decide
theorem D1check_14 : ∀ j : Fin 26, coefficient 1 (label (xs 14)) (label (ys j)) = D1 j 14 := by decide
theorem D1check_15 : ∀ j : Fin 26, coefficient 1 (label (xs 15)) (label (ys j)) = D1 j 15 := by decide
theorem D1check_16 : ∀ j : Fin 26, coefficient 1 (label (xs 16)) (label (ys j)) = D1 j 16 := by decide
theorem D1check_17 : ∀ j : Fin 26, coefficient 1 (label (xs 17)) (label (ys j)) = D1 j 17 := by decide
theorem D1check_18 : ∀ j : Fin 26, coefficient 1 (label (xs 18)) (label (ys j)) = D1 j 18 := by decide
theorem D1check_19 : ∀ j : Fin 26, coefficient 1 (label (xs 19)) (label (ys j)) = D1 j 19 := by decide
theorem D1check_20 : ∀ j : Fin 26, coefficient 1 (label (xs 20)) (label (ys j)) = D1 j 20 := by decide
theorem D1check_21 : ∀ j : Fin 26, coefficient 1 (label (xs 21)) (label (ys j)) = D1 j 21 := by decide
theorem D1check_22 : ∀ j : Fin 26, coefficient 1 (label (xs 22)) (label (ys j)) = D1 j 22 := by decide
theorem D1check_23 : ∀ j : Fin 26, coefficient 1 (label (xs 23)) (label (ys j)) = D1 j 23 := by decide
theorem D1check_24 : ∀ j : Fin 26, coefficient 1 (label (xs 24)) (label (ys j)) = D1 j 24 := by decide
theorem D1check_25 : ∀ j : Fin 26, coefficient 1 (label (xs 25)) (label (ys j)) = D1 j 25 := by decide
theorem D1check_26 : ∀ j : Fin 26, coefficient 1 (label (xs 26)) (label (ys j)) = D1 j 26 := by decide
theorem D1check : ∀ i : Fin 27, ∀ j : Fin 26, coefficient 1 (label (xs i)) (label (ys j)) = D1 j i := by
  intro i
  fin_cases i
  · exact D1check_0
  · exact D1check_1
  · exact D1check_2
  · exact D1check_3
  · exact D1check_4
  · exact D1check_5
  · exact D1check_6
  · exact D1check_7
  · exact D1check_8
  · exact D1check_9
  · exact D1check_10
  · exact D1check_11
  · exact D1check_12
  · exact D1check_13
  · exact D1check_14
  · exact D1check_15
  · exact D1check_16
  · exact D1check_17
  · exact D1check_18
  · exact D1check_19
  · exact D1check_20
  · exact D1check_21
  · exact D1check_22
  · exact D1check_23
  · exact D1check_24
  · exact D1check_25
  · exact D1check_26

end OMA.Aux_mo_404473
namespace OMA.Aux_mo_404473
open OMA.S_mo_404473 OMA.S_mo_404473.TorusLink Matrix

def D2 : Matrix (Fin 33) (Fin 27) (ZMod 2) := fun i j => if ((![308, 1024, 0, 0, 0, 0, 0, 0, 0, 8, 164112, 2359316, 128, 0, 0, 0, 0, 0, 0, 16777216, 0, 2369536, 0, 65536, 0, 0, 0, 0, 33949696, 524288, 0, 0, 37912576] : Fin 33 → ℕ) i).testBit j.val then 1 else 0
theorem D2check_0 : ∀ j : Fin 33, coefficient 2 (label (xs 0)) (label (zs j)) = D2 j 0 := by decide
theorem D2check_1 : ∀ j : Fin 33, coefficient 2 (label (xs 1)) (label (zs j)) = D2 j 1 := by decide
theorem D2check_2 : ∀ j : Fin 33, coefficient 2 (label (xs 2)) (label (zs j)) = D2 j 2 := by decide
theorem D2check_3 : ∀ j : Fin 33, coefficient 2 (label (xs 3)) (label (zs j)) = D2 j 3 := by decide
theorem D2check_4 : ∀ j : Fin 33, coefficient 2 (label (xs 4)) (label (zs j)) = D2 j 4 := by decide
theorem D2check_5 : ∀ j : Fin 33, coefficient 2 (label (xs 5)) (label (zs j)) = D2 j 5 := by decide
theorem D2check_6 : ∀ j : Fin 33, coefficient 2 (label (xs 6)) (label (zs j)) = D2 j 6 := by decide
theorem D2check_7 : ∀ j : Fin 33, coefficient 2 (label (xs 7)) (label (zs j)) = D2 j 7 := by decide
theorem D2check_8 : ∀ j : Fin 33, coefficient 2 (label (xs 8)) (label (zs j)) = D2 j 8 := by decide
theorem D2check_9 : ∀ j : Fin 33, coefficient 2 (label (xs 9)) (label (zs j)) = D2 j 9 := by decide
theorem D2check_10 : ∀ j : Fin 33, coefficient 2 (label (xs 10)) (label (zs j)) = D2 j 10 := by decide
theorem D2check_11 : ∀ j : Fin 33, coefficient 2 (label (xs 11)) (label (zs j)) = D2 j 11 := by decide
theorem D2check_12 : ∀ j : Fin 33, coefficient 2 (label (xs 12)) (label (zs j)) = D2 j 12 := by decide
theorem D2check_13 : ∀ j : Fin 33, coefficient 2 (label (xs 13)) (label (zs j)) = D2 j 13 := by decide
theorem D2check_14 : ∀ j : Fin 33, coefficient 2 (label (xs 14)) (label (zs j)) = D2 j 14 := by decide
theorem D2check_15 : ∀ j : Fin 33, coefficient 2 (label (xs 15)) (label (zs j)) = D2 j 15 := by decide
theorem D2check_16 : ∀ j : Fin 33, coefficient 2 (label (xs 16)) (label (zs j)) = D2 j 16 := by decide
theorem D2check_17 : ∀ j : Fin 33, coefficient 2 (label (xs 17)) (label (zs j)) = D2 j 17 := by decide
theorem D2check_18 : ∀ j : Fin 33, coefficient 2 (label (xs 18)) (label (zs j)) = D2 j 18 := by decide
theorem D2check_19 : ∀ j : Fin 33, coefficient 2 (label (xs 19)) (label (zs j)) = D2 j 19 := by decide
theorem D2check_20 : ∀ j : Fin 33, coefficient 2 (label (xs 20)) (label (zs j)) = D2 j 20 := by decide
theorem D2check_21 : ∀ j : Fin 33, coefficient 2 (label (xs 21)) (label (zs j)) = D2 j 21 := by decide
theorem D2check_22 : ∀ j : Fin 33, coefficient 2 (label (xs 22)) (label (zs j)) = D2 j 22 := by decide
theorem D2check_23 : ∀ j : Fin 33, coefficient 2 (label (xs 23)) (label (zs j)) = D2 j 23 := by decide
theorem D2check_24 : ∀ j : Fin 33, coefficient 2 (label (xs 24)) (label (zs j)) = D2 j 24 := by decide
theorem D2check_25 : ∀ j : Fin 33, coefficient 2 (label (xs 25)) (label (zs j)) = D2 j 25 := by decide
theorem D2check_26 : ∀ j : Fin 33, coefficient 2 (label (xs 26)) (label (zs j)) = D2 j 26 := by decide
theorem D2check : ∀ i : Fin 27, ∀ j : Fin 33, coefficient 2 (label (xs i)) (label (zs j)) = D2 j i := by
  intro i
  fin_cases i
  · exact D2check_0
  · exact D2check_1
  · exact D2check_2
  · exact D2check_3
  · exact D2check_4
  · exact D2check_5
  · exact D2check_6
  · exact D2check_7
  · exact D2check_8
  · exact D2check_9
  · exact D2check_10
  · exact D2check_11
  · exact D2check_12
  · exact D2check_13
  · exact D2check_14
  · exact D2check_15
  · exact D2check_16
  · exact D2check_17
  · exact D2check_18
  · exact D2check_19
  · exact D2check_20
  · exact D2check_21
  · exact D2check_22
  · exact D2check_23
  · exact D2check_24
  · exact D2check_25
  · exact D2check_26

def A1 : Matrix (Fin 33) (Fin 48) (ZMod 2) := fun i j => if ((![255, 68866, 139521, 180738, 1310980, 2359560, 2621960, 8659984, 4458528, 8949792, 15925440, 1056964611, 26860322824, 105243475972, 139619991560, 276085866528, 551970406416, 552037515296, 296889614400, 721822941248, 619012161664, 16492724749056, 18691831896064, 36283950850048, 37383529594880, 26388816003072, 39582687166464, 43981002113024, 214407989428224, 79237852692480, 74912821673984, 149550763343872, 264707436969984] : Fin 33 → ℕ) i).testBit j.val then 1 else 0
theorem A1check_0 : ∀ j : Fin 33, coefficient 1 (label (ws 0)) (label (zs j)) = A1 j 0 := by decide
theorem A1check_1 : ∀ j : Fin 33, coefficient 1 (label (ws 1)) (label (zs j)) = A1 j 1 := by decide
theorem A1check_2 : ∀ j : Fin 33, coefficient 1 (label (ws 2)) (label (zs j)) = A1 j 2 := by decide
theorem A1check_3 : ∀ j : Fin 33, coefficient 1 (label (ws 3)) (label (zs j)) = A1 j 3 := by decide
theorem A1check_4 : ∀ j : Fin 33, coefficient 1 (label (ws 4)) (label (zs j)) = A1 j 4 := by decide
theorem A1check_5 : ∀ j : Fin 33, coefficient 1 (label (ws 5)) (label (zs j)) = A1 j 5 := by decide
theorem A1check_6 : ∀ j : Fin 33, coefficient 1 (label (ws 6)) (label (zs j)) = A1 j 6 := by decide
theorem A1check_7 : ∀ j : Fin 33, coefficient 1 (label (ws 7)) (label (zs j)) = A1 j 7 := by decide
theorem A1check_8 : ∀ j : Fin 33, coefficient 1 (label (ws 8)) (label (zs j)) = A1 j 8 := by decide
theorem A1check_9 : ∀ j : Fin 33, coefficient 1 (label (ws 9)) (label (zs j)) = A1 j 9 := by decide
theorem A1check_10 : ∀ j : Fin 33, coefficient 1 (label (ws 10)) (label (zs j)) = A1 j 10 := by decide
theorem A1check_11 : ∀ j : Fin 33, coefficient 1 (label (ws 11)) (label (zs j)) = A1 j 11 := by decide
theorem A1check_12 : ∀ j : Fin 33, coefficient 1 (label (ws 12)) (label (zs j)) = A1 j 12 := by decide
theorem A1check_13 : ∀ j : Fin 33, coefficient 1 (label (ws 13)) (label (zs j)) = A1 j 13 := by decide
theorem A1check_14 : ∀ j : Fin 33, coefficient 1 (label (ws 14)) (label (zs j)) = A1 j 14 := by decide
theorem A1check_15 : ∀ j : Fin 33, coefficient 1 (label (ws 15)) (label (zs j)) = A1 j 15 := by decide
theorem A1check_16 : ∀ j : Fin 33, coefficient 1 (label (ws 16)) (label (zs j)) = A1 j 16 := by decide
theorem A1check_17 : ∀ j : Fin 33, coefficient 1 (label (ws 17)) (label (zs j)) = A1 j 17 := by decide
theorem A1check_18 : ∀ j : Fin 33, coefficient 1 (label (ws 18)) (label (zs j)) = A1 j 18 := by decide
theorem A1check_19 : ∀ j : Fin 33, coefficient 1 (label (ws 19)) (label (zs j)) = A1 j 19 := by decide
theorem A1check_20 : ∀ j : Fin 33, coefficient 1 (label (ws 20)) (label (zs j)) = A1 j 20 := by decide
theorem A1check_21 : ∀ j : Fin 33, coefficient 1 (label (ws 21)) (label (zs j)) = A1 j 21 := by decide
theorem A1check_22 : ∀ j : Fin 33, coefficient 1 (label (ws 22)) (label (zs j)) = A1 j 22 := by decide
theorem A1check_23 : ∀ j : Fin 33, coefficient 1 (label (ws 23)) (label (zs j)) = A1 j 23 := by decide
theorem A1check_24 : ∀ j : Fin 33, coefficient 1 (label (ws 24)) (label (zs j)) = A1 j 24 := by decide
theorem A1check_25 : ∀ j : Fin 33, coefficient 1 (label (ws 25)) (label (zs j)) = A1 j 25 := by decide
theorem A1check_26 : ∀ j : Fin 33, coefficient 1 (label (ws 26)) (label (zs j)) = A1 j 26 := by decide
theorem A1check_27 : ∀ j : Fin 33, coefficient 1 (label (ws 27)) (label (zs j)) = A1 j 27 := by decide
theorem A1check_28 : ∀ j : Fin 33, coefficient 1 (label (ws 28)) (label (zs j)) = A1 j 28 := by decide
theorem A1check_29 : ∀ j : Fin 33, coefficient 1 (label (ws 29)) (label (zs j)) = A1 j 29 := by decide
theorem A1check_30 : ∀ j : Fin 33, coefficient 1 (label (ws 30)) (label (zs j)) = A1 j 30 := by decide
theorem A1check_31 : ∀ j : Fin 33, coefficient 1 (label (ws 31)) (label (zs j)) = A1 j 31 := by decide
theorem A1check_32 : ∀ j : Fin 33, coefficient 1 (label (ws 32)) (label (zs j)) = A1 j 32 := by decide
theorem A1check_33 : ∀ j : Fin 33, coefficient 1 (label (ws 33)) (label (zs j)) = A1 j 33 := by decide
theorem A1check_34 : ∀ j : Fin 33, coefficient 1 (label (ws 34)) (label (zs j)) = A1 j 34 := by decide
theorem A1check_35 : ∀ j : Fin 33, coefficient 1 (label (ws 35)) (label (zs j)) = A1 j 35 := by decide
theorem A1check_36 : ∀ j : Fin 33, coefficient 1 (label (ws 36)) (label (zs j)) = A1 j 36 := by decide
theorem A1check_37 : ∀ j : Fin 33, coefficient 1 (label (ws 37)) (label (zs j)) = A1 j 37 := by decide
theorem A1check_38 : ∀ j : Fin 33, coefficient 1 (label (ws 38)) (label (zs j)) = A1 j 38 := by decide
theorem A1check_39 : ∀ j : Fin 33, coefficient 1 (label (ws 39)) (label (zs j)) = A1 j 39 := by decide
theorem A1check_40 : ∀ j : Fin 33, coefficient 1 (label (ws 40)) (label (zs j)) = A1 j 40 := by decide
theorem A1check_41 : ∀ j : Fin 33, coefficient 1 (label (ws 41)) (label (zs j)) = A1 j 41 := by decide
theorem A1check_42 : ∀ j : Fin 33, coefficient 1 (label (ws 42)) (label (zs j)) = A1 j 42 := by decide
theorem A1check_43 : ∀ j : Fin 33, coefficient 1 (label (ws 43)) (label (zs j)) = A1 j 43 := by decide
theorem A1check_44 : ∀ j : Fin 33, coefficient 1 (label (ws 44)) (label (zs j)) = A1 j 44 := by decide
theorem A1check_45 : ∀ j : Fin 33, coefficient 1 (label (ws 45)) (label (zs j)) = A1 j 45 := by decide
theorem A1check_46 : ∀ j : Fin 33, coefficient 1 (label (ws 46)) (label (zs j)) = A1 j 46 := by decide
theorem A1check_47 : ∀ j : Fin 33, coefficient 1 (label (ws 47)) (label (zs j)) = A1 j 47 := by decide
theorem A1check : ∀ i : Fin 48, ∀ j : Fin 33, coefficient 1 (label (ws i)) (label (zs j)) = A1 j i := by
  intro i
  fin_cases i
  · exact A1check_0
  · exact A1check_1
  · exact A1check_2
  · exact A1check_3
  · exact A1check_4
  · exact A1check_5
  · exact A1check_6
  · exact A1check_7
  · exact A1check_8
  · exact A1check_9
  · exact A1check_10
  · exact A1check_11
  · exact A1check_12
  · exact A1check_13
  · exact A1check_14
  · exact A1check_15
  · exact A1check_16
  · exact A1check_17
  · exact A1check_18
  · exact A1check_19
  · exact A1check_20
  · exact A1check_21
  · exact A1check_22
  · exact A1check_23
  · exact A1check_24
  · exact A1check_25
  · exact A1check_26
  · exact A1check_27
  · exact A1check_28
  · exact A1check_29
  · exact A1check_30
  · exact A1check_31
  · exact A1check_32
  · exact A1check_33
  · exact A1check_34
  · exact A1check_35
  · exact A1check_36
  · exact A1check_37
  · exact A1check_38
  · exact A1check_39
  · exact A1check_40
  · exact A1check_41
  · exact A1check_42
  · exact A1check_43
  · exact A1check_44
  · exact A1check_45
  · exact A1check_46
  · exact A1check_47

def B1 : Matrix (Fin 27) (Fin 12) (ZMod 2) := fun i j => if ((![15, 34, 17, 34, 60, 195, 68, 68, 136, 240, 514, 257, 514, 780, 544, 272, 544, 960, 3075, 1028, 1028, 2056, 3120, 1088, 1088, 2176, 3840] : Fin 27 → ℕ) i).testBit j.val then 1 else 0
theorem B1check_0 : ∀ j : Fin 27, coefficient 1 (label (us 0)) (label (xs j)) = B1 j 0 := by decide
theorem B1check_1 : ∀ j : Fin 27, coefficient 1 (label (us 1)) (label (xs j)) = B1 j 1 := by decide
theorem B1check_2 : ∀ j : Fin 27, coefficient 1 (label (us 2)) (label (xs j)) = B1 j 2 := by decide
theorem B1check_3 : ∀ j : Fin 27, coefficient 1 (label (us 3)) (label (xs j)) = B1 j 3 := by decide
theorem B1check_4 : ∀ j : Fin 27, coefficient 1 (label (us 4)) (label (xs j)) = B1 j 4 := by decide
theorem B1check_5 : ∀ j : Fin 27, coefficient 1 (label (us 5)) (label (xs j)) = B1 j 5 := by decide
theorem B1check_6 : ∀ j : Fin 27, coefficient 1 (label (us 6)) (label (xs j)) = B1 j 6 := by decide
theorem B1check_7 : ∀ j : Fin 27, coefficient 1 (label (us 7)) (label (xs j)) = B1 j 7 := by decide
theorem B1check_8 : ∀ j : Fin 27, coefficient 1 (label (us 8)) (label (xs j)) = B1 j 8 := by decide
theorem B1check_9 : ∀ j : Fin 27, coefficient 1 (label (us 9)) (label (xs j)) = B1 j 9 := by decide
theorem B1check_10 : ∀ j : Fin 27, coefficient 1 (label (us 10)) (label (xs j)) = B1 j 10 := by decide
theorem B1check_11 : ∀ j : Fin 27, coefficient 1 (label (us 11)) (label (xs j)) = B1 j 11 := by decide
theorem B1check : ∀ i : Fin 12, ∀ j : Fin 27, coefficient 1 (label (us i)) (label (xs j)) = B1 j i := by
  intro i
  fin_cases i
  · exact B1check_0
  · exact B1check_1
  · exact B1check_2
  · exact B1check_3
  · exact B1check_4
  · exact B1check_5
  · exact B1check_6
  · exact B1check_7
  · exact B1check_8
  · exact B1check_9
  · exact B1check_10
  · exact B1check_11

theorem xs_grade : ∀ i : Fin 27, delta (xs i) = 3 ∧ h (xs i) = 2 := by decide
theorem xs_injaux_0 : ∀ j : Fin 27, label (xs 0) = label (xs j) → (0 : Fin 27) = j := by decide
theorem xs_injaux_1 : ∀ j : Fin 27, label (xs 1) = label (xs j) → (1 : Fin 27) = j := by decide
theorem xs_injaux_2 : ∀ j : Fin 27, label (xs 2) = label (xs j) → (2 : Fin 27) = j := by decide
theorem xs_injaux_3 : ∀ j : Fin 27, label (xs 3) = label (xs j) → (3 : Fin 27) = j := by decide
theorem xs_injaux_4 : ∀ j : Fin 27, label (xs 4) = label (xs j) → (4 : Fin 27) = j := by decide
theorem xs_injaux_5 : ∀ j : Fin 27, label (xs 5) = label (xs j) → (5 : Fin 27) = j := by decide
theorem xs_injaux_6 : ∀ j : Fin 27, label (xs 6) = label (xs j) → (6 : Fin 27) = j := by decide
theorem xs_injaux_7 : ∀ j : Fin 27, label (xs 7) = label (xs j) → (7 : Fin 27) = j := by decide
theorem xs_injaux_8 : ∀ j : Fin 27, label (xs 8) = label (xs j) → (8 : Fin 27) = j := by decide
theorem xs_injaux_9 : ∀ j : Fin 27, label (xs 9) = label (xs j) → (9 : Fin 27) = j := by decide
theorem xs_injaux_10 : ∀ j : Fin 27, label (xs 10) = label (xs j) → (10 : Fin 27) = j := by decide
theorem xs_injaux_11 : ∀ j : Fin 27, label (xs 11) = label (xs j) → (11 : Fin 27) = j := by decide
theorem xs_injaux_12 : ∀ j : Fin 27, label (xs 12) = label (xs j) → (12 : Fin 27) = j := by decide
theorem xs_injaux_13 : ∀ j : Fin 27, label (xs 13) = label (xs j) → (13 : Fin 27) = j := by decide
theorem xs_injaux_14 : ∀ j : Fin 27, label (xs 14) = label (xs j) → (14 : Fin 27) = j := by decide
theorem xs_injaux_15 : ∀ j : Fin 27, label (xs 15) = label (xs j) → (15 : Fin 27) = j := by decide
theorem xs_injaux_16 : ∀ j : Fin 27, label (xs 16) = label (xs j) → (16 : Fin 27) = j := by decide
theorem xs_injaux_17 : ∀ j : Fin 27, label (xs 17) = label (xs j) → (17 : Fin 27) = j := by decide
theorem xs_injaux_18 : ∀ j : Fin 27, label (xs 18) = label (xs j) → (18 : Fin 27) = j := by decide
theorem xs_injaux_19 : ∀ j : Fin 27, label (xs 19) = label (xs j) → (19 : Fin 27) = j := by decide
theorem xs_injaux_20 : ∀ j : Fin 27, label (xs 20) = label (xs j) → (20 : Fin 27) = j := by decide
theorem xs_injaux_21 : ∀ j : Fin 27, label (xs 21) = label (xs j) → (21 : Fin 27) = j := by decide
theorem xs_injaux_22 : ∀ j : Fin 27, label (xs 22) = label (xs j) → (22 : Fin 27) = j := by decide
theorem xs_injaux_23 : ∀ j : Fin 27, label (xs 23) = label (xs j) → (23 : Fin 27) = j := by decide
theorem xs_injaux_24 : ∀ j : Fin 27, label (xs 24) = label (xs j) → (24 : Fin 27) = j := by decide
theorem xs_injaux_25 : ∀ j : Fin 27, label (xs 25) = label (xs j) → (25 : Fin 27) = j := by decide
theorem xs_injaux_26 : ∀ j : Fin 27, label (xs 26) = label (xs j) → (26 : Fin 27) = j := by decide
theorem xs_injaux : ∀ i : Fin 27, ∀ j : Fin 27, label (xs i) = label (xs j) → (i : Fin 27) = j := by
  intro i
  fin_cases i
  · exact xs_injaux_0
  · exact xs_injaux_1
  · exact xs_injaux_2
  · exact xs_injaux_3
  · exact xs_injaux_4
  · exact xs_injaux_5
  · exact xs_injaux_6
  · exact xs_injaux_7
  · exact xs_injaux_8
  · exact xs_injaux_9
  · exact xs_injaux_10
  · exact xs_injaux_11
  · exact xs_injaux_12
  · exact xs_injaux_13
  · exact xs_injaux_14
  · exact xs_injaux_15
  · exact xs_injaux_16
  · exact xs_injaux_17
  · exact xs_injaux_18
  · exact xs_injaux_19
  · exact xs_injaux_20
  · exact xs_injaux_21
  · exact xs_injaux_22
  · exact xs_injaux_23
  · exact xs_injaux_24
  · exact xs_injaux_25
  · exact xs_injaux_26

theorem xs_inj : Function.Injective xs := by
  intro i j he
  exact xs_injaux i j (congrArg label he)
theorem ys_grade : ∀ i : Fin 26, delta (ys i) = 1 ∧ h (ys i) = 3 := by decide
theorem ys_injaux_0 : ∀ j : Fin 26, label (ys 0) = label (ys j) → (0 : Fin 26) = j := by decide
theorem ys_injaux_1 : ∀ j : Fin 26, label (ys 1) = label (ys j) → (1 : Fin 26) = j := by decide
theorem ys_injaux_2 : ∀ j : Fin 26, label (ys 2) = label (ys j) → (2 : Fin 26) = j := by decide
theorem ys_injaux_3 : ∀ j : Fin 26, label (ys 3) = label (ys j) → (3 : Fin 26) = j := by decide
theorem ys_injaux_4 : ∀ j : Fin 26, label (ys 4) = label (ys j) → (4 : Fin 26) = j := by decide
theorem ys_injaux_5 : ∀ j : Fin 26, label (ys 5) = label (ys j) → (5 : Fin 26) = j := by decide
theorem ys_injaux_6 : ∀ j : Fin 26, label (ys 6) = label (ys j) → (6 : Fin 26) = j := by decide
theorem ys_injaux_7 : ∀ j : Fin 26, label (ys 7) = label (ys j) → (7 : Fin 26) = j := by decide
theorem ys_injaux_8 : ∀ j : Fin 26, label (ys 8) = label (ys j) → (8 : Fin 26) = j := by decide
theorem ys_injaux_9 : ∀ j : Fin 26, label (ys 9) = label (ys j) → (9 : Fin 26) = j := by decide
theorem ys_injaux_10 : ∀ j : Fin 26, label (ys 10) = label (ys j) → (10 : Fin 26) = j := by decide
theorem ys_injaux_11 : ∀ j : Fin 26, label (ys 11) = label (ys j) → (11 : Fin 26) = j := by decide
theorem ys_injaux_12 : ∀ j : Fin 26, label (ys 12) = label (ys j) → (12 : Fin 26) = j := by decide
theorem ys_injaux_13 : ∀ j : Fin 26, label (ys 13) = label (ys j) → (13 : Fin 26) = j := by decide
theorem ys_injaux_14 : ∀ j : Fin 26, label (ys 14) = label (ys j) → (14 : Fin 26) = j := by decide
theorem ys_injaux_15 : ∀ j : Fin 26, label (ys 15) = label (ys j) → (15 : Fin 26) = j := by decide
theorem ys_injaux_16 : ∀ j : Fin 26, label (ys 16) = label (ys j) → (16 : Fin 26) = j := by decide
theorem ys_injaux_17 : ∀ j : Fin 26, label (ys 17) = label (ys j) → (17 : Fin 26) = j := by decide
theorem ys_injaux_18 : ∀ j : Fin 26, label (ys 18) = label (ys j) → (18 : Fin 26) = j := by decide
theorem ys_injaux_19 : ∀ j : Fin 26, label (ys 19) = label (ys j) → (19 : Fin 26) = j := by decide
theorem ys_injaux_20 : ∀ j : Fin 26, label (ys 20) = label (ys j) → (20 : Fin 26) = j := by decide
theorem ys_injaux_21 : ∀ j : Fin 26, label (ys 21) = label (ys j) → (21 : Fin 26) = j := by decide
theorem ys_injaux_22 : ∀ j : Fin 26, label (ys 22) = label (ys j) → (22 : Fin 26) = j := by decide
theorem ys_injaux_23 : ∀ j : Fin 26, label (ys 23) = label (ys j) → (23 : Fin 26) = j := by decide
theorem ys_injaux_24 : ∀ j : Fin 26, label (ys 24) = label (ys j) → (24 : Fin 26) = j := by decide
theorem ys_injaux_25 : ∀ j : Fin 26, label (ys 25) = label (ys j) → (25 : Fin 26) = j := by decide
theorem ys_injaux : ∀ i : Fin 26, ∀ j : Fin 26, label (ys i) = label (ys j) → (i : Fin 26) = j := by
  intro i
  fin_cases i
  · exact ys_injaux_0
  · exact ys_injaux_1
  · exact ys_injaux_2
  · exact ys_injaux_3
  · exact ys_injaux_4
  · exact ys_injaux_5
  · exact ys_injaux_6
  · exact ys_injaux_7
  · exact ys_injaux_8
  · exact ys_injaux_9
  · exact ys_injaux_10
  · exact ys_injaux_11
  · exact ys_injaux_12
  · exact ys_injaux_13
  · exact ys_injaux_14
  · exact ys_injaux_15
  · exact ys_injaux_16
  · exact ys_injaux_17
  · exact ys_injaux_18
  · exact ys_injaux_19
  · exact ys_injaux_20
  · exact ys_injaux_21
  · exact ys_injaux_22
  · exact ys_injaux_23
  · exact ys_injaux_24
  · exact ys_injaux_25

theorem ys_inj : Function.Injective ys := by
  intro i j he
  exact ys_injaux i j (congrArg label he)
theorem zs_grade : ∀ i : Fin 33, delta (zs i) = 1 ∧ h (zs i) = 4 := by decide
theorem zs_injaux_0 : ∀ j : Fin 33, label (zs 0) = label (zs j) → (0 : Fin 33) = j := by decide
theorem zs_injaux_1 : ∀ j : Fin 33, label (zs 1) = label (zs j) → (1 : Fin 33) = j := by decide
theorem zs_injaux_2 : ∀ j : Fin 33, label (zs 2) = label (zs j) → (2 : Fin 33) = j := by decide
theorem zs_injaux_3 : ∀ j : Fin 33, label (zs 3) = label (zs j) → (3 : Fin 33) = j := by decide
theorem zs_injaux_4 : ∀ j : Fin 33, label (zs 4) = label (zs j) → (4 : Fin 33) = j := by decide
theorem zs_injaux_5 : ∀ j : Fin 33, label (zs 5) = label (zs j) → (5 : Fin 33) = j := by decide
theorem zs_injaux_6 : ∀ j : Fin 33, label (zs 6) = label (zs j) → (6 : Fin 33) = j := by decide
theorem zs_injaux_7 : ∀ j : Fin 33, label (zs 7) = label (zs j) → (7 : Fin 33) = j := by decide
theorem zs_injaux_8 : ∀ j : Fin 33, label (zs 8) = label (zs j) → (8 : Fin 33) = j := by decide
theorem zs_injaux_9 : ∀ j : Fin 33, label (zs 9) = label (zs j) → (9 : Fin 33) = j := by decide
theorem zs_injaux_10 : ∀ j : Fin 33, label (zs 10) = label (zs j) → (10 : Fin 33) = j := by decide
theorem zs_injaux_11 : ∀ j : Fin 33, label (zs 11) = label (zs j) → (11 : Fin 33) = j := by decide
theorem zs_injaux_12 : ∀ j : Fin 33, label (zs 12) = label (zs j) → (12 : Fin 33) = j := by decide
theorem zs_injaux_13 : ∀ j : Fin 33, label (zs 13) = label (zs j) → (13 : Fin 33) = j := by decide
theorem zs_injaux_14 : ∀ j : Fin 33, label (zs 14) = label (zs j) → (14 : Fin 33) = j := by decide
theorem zs_injaux_15 : ∀ j : Fin 33, label (zs 15) = label (zs j) → (15 : Fin 33) = j := by decide
theorem zs_injaux_16 : ∀ j : Fin 33, label (zs 16) = label (zs j) → (16 : Fin 33) = j := by decide
theorem zs_injaux_17 : ∀ j : Fin 33, label (zs 17) = label (zs j) → (17 : Fin 33) = j := by decide
theorem zs_injaux_18 : ∀ j : Fin 33, label (zs 18) = label (zs j) → (18 : Fin 33) = j := by decide
theorem zs_injaux_19 : ∀ j : Fin 33, label (zs 19) = label (zs j) → (19 : Fin 33) = j := by decide
theorem zs_injaux_20 : ∀ j : Fin 33, label (zs 20) = label (zs j) → (20 : Fin 33) = j := by decide
theorem zs_injaux_21 : ∀ j : Fin 33, label (zs 21) = label (zs j) → (21 : Fin 33) = j := by decide
theorem zs_injaux_22 : ∀ j : Fin 33, label (zs 22) = label (zs j) → (22 : Fin 33) = j := by decide
theorem zs_injaux_23 : ∀ j : Fin 33, label (zs 23) = label (zs j) → (23 : Fin 33) = j := by decide
theorem zs_injaux_24 : ∀ j : Fin 33, label (zs 24) = label (zs j) → (24 : Fin 33) = j := by decide
theorem zs_injaux_25 : ∀ j : Fin 33, label (zs 25) = label (zs j) → (25 : Fin 33) = j := by decide
theorem zs_injaux_26 : ∀ j : Fin 33, label (zs 26) = label (zs j) → (26 : Fin 33) = j := by decide
theorem zs_injaux_27 : ∀ j : Fin 33, label (zs 27) = label (zs j) → (27 : Fin 33) = j := by decide
theorem zs_injaux_28 : ∀ j : Fin 33, label (zs 28) = label (zs j) → (28 : Fin 33) = j := by decide
theorem zs_injaux_29 : ∀ j : Fin 33, label (zs 29) = label (zs j) → (29 : Fin 33) = j := by decide
theorem zs_injaux_30 : ∀ j : Fin 33, label (zs 30) = label (zs j) → (30 : Fin 33) = j := by decide
theorem zs_injaux_31 : ∀ j : Fin 33, label (zs 31) = label (zs j) → (31 : Fin 33) = j := by decide
theorem zs_injaux_32 : ∀ j : Fin 33, label (zs 32) = label (zs j) → (32 : Fin 33) = j := by decide
theorem zs_injaux : ∀ i : Fin 33, ∀ j : Fin 33, label (zs i) = label (zs j) → (i : Fin 33) = j := by
  intro i
  fin_cases i
  · exact zs_injaux_0
  · exact zs_injaux_1
  · exact zs_injaux_2
  · exact zs_injaux_3
  · exact zs_injaux_4
  · exact zs_injaux_5
  · exact zs_injaux_6
  · exact zs_injaux_7
  · exact zs_injaux_8
  · exact zs_injaux_9
  · exact zs_injaux_10
  · exact zs_injaux_11
  · exact zs_injaux_12
  · exact zs_injaux_13
  · exact zs_injaux_14
  · exact zs_injaux_15
  · exact zs_injaux_16
  · exact zs_injaux_17
  · exact zs_injaux_18
  · exact zs_injaux_19
  · exact zs_injaux_20
  · exact zs_injaux_21
  · exact zs_injaux_22
  · exact zs_injaux_23
  · exact zs_injaux_24
  · exact zs_injaux_25
  · exact zs_injaux_26
  · exact zs_injaux_27
  · exact zs_injaux_28
  · exact zs_injaux_29
  · exact zs_injaux_30
  · exact zs_injaux_31
  · exact zs_injaux_32

theorem zs_inj : Function.Injective zs := by
  intro i j he
  exact zs_injaux i j (congrArg label he)
theorem ws_grade : ∀ i : Fin 48, delta (ws i) = 3 ∧ h (ws i) = 3 := by decide
theorem ws_injaux_0 : ∀ j : Fin 48, label (ws 0) = label (ws j) → (0 : Fin 48) = j := by decide
theorem ws_injaux_1 : ∀ j : Fin 48, label (ws 1) = label (ws j) → (1 : Fin 48) = j := by decide
theorem ws_injaux_2 : ∀ j : Fin 48, label (ws 2) = label (ws j) → (2 : Fin 48) = j := by decide
theorem ws_injaux_3 : ∀ j : Fin 48, label (ws 3) = label (ws j) → (3 : Fin 48) = j := by decide
theorem ws_injaux_4 : ∀ j : Fin 48, label (ws 4) = label (ws j) → (4 : Fin 48) = j := by decide
theorem ws_injaux_5 : ∀ j : Fin 48, label (ws 5) = label (ws j) → (5 : Fin 48) = j := by decide
theorem ws_injaux_6 : ∀ j : Fin 48, label (ws 6) = label (ws j) → (6 : Fin 48) = j := by decide
theorem ws_injaux_7 : ∀ j : Fin 48, label (ws 7) = label (ws j) → (7 : Fin 48) = j := by decide
theorem ws_injaux_8 : ∀ j : Fin 48, label (ws 8) = label (ws j) → (8 : Fin 48) = j := by decide
theorem ws_injaux_9 : ∀ j : Fin 48, label (ws 9) = label (ws j) → (9 : Fin 48) = j := by decide
theorem ws_injaux_10 : ∀ j : Fin 48, label (ws 10) = label (ws j) → (10 : Fin 48) = j := by decide
theorem ws_injaux_11 : ∀ j : Fin 48, label (ws 11) = label (ws j) → (11 : Fin 48) = j := by decide
theorem ws_injaux_12 : ∀ j : Fin 48, label (ws 12) = label (ws j) → (12 : Fin 48) = j := by decide
theorem ws_injaux_13 : ∀ j : Fin 48, label (ws 13) = label (ws j) → (13 : Fin 48) = j := by decide
theorem ws_injaux_14 : ∀ j : Fin 48, label (ws 14) = label (ws j) → (14 : Fin 48) = j := by decide
theorem ws_injaux_15 : ∀ j : Fin 48, label (ws 15) = label (ws j) → (15 : Fin 48) = j := by decide
theorem ws_injaux_16 : ∀ j : Fin 48, label (ws 16) = label (ws j) → (16 : Fin 48) = j := by decide
theorem ws_injaux_17 : ∀ j : Fin 48, label (ws 17) = label (ws j) → (17 : Fin 48) = j := by decide
theorem ws_injaux_18 : ∀ j : Fin 48, label (ws 18) = label (ws j) → (18 : Fin 48) = j := by decide
theorem ws_injaux_19 : ∀ j : Fin 48, label (ws 19) = label (ws j) → (19 : Fin 48) = j := by decide
theorem ws_injaux_20 : ∀ j : Fin 48, label (ws 20) = label (ws j) → (20 : Fin 48) = j := by decide
theorem ws_injaux_21 : ∀ j : Fin 48, label (ws 21) = label (ws j) → (21 : Fin 48) = j := by decide
theorem ws_injaux_22 : ∀ j : Fin 48, label (ws 22) = label (ws j) → (22 : Fin 48) = j := by decide
theorem ws_injaux_23 : ∀ j : Fin 48, label (ws 23) = label (ws j) → (23 : Fin 48) = j := by decide
theorem ws_injaux_24 : ∀ j : Fin 48, label (ws 24) = label (ws j) → (24 : Fin 48) = j := by decide
theorem ws_injaux_25 : ∀ j : Fin 48, label (ws 25) = label (ws j) → (25 : Fin 48) = j := by decide
theorem ws_injaux_26 : ∀ j : Fin 48, label (ws 26) = label (ws j) → (26 : Fin 48) = j := by decide
theorem ws_injaux_27 : ∀ j : Fin 48, label (ws 27) = label (ws j) → (27 : Fin 48) = j := by decide
theorem ws_injaux_28 : ∀ j : Fin 48, label (ws 28) = label (ws j) → (28 : Fin 48) = j := by decide
theorem ws_injaux_29 : ∀ j : Fin 48, label (ws 29) = label (ws j) → (29 : Fin 48) = j := by decide
theorem ws_injaux_30 : ∀ j : Fin 48, label (ws 30) = label (ws j) → (30 : Fin 48) = j := by decide
theorem ws_injaux_31 : ∀ j : Fin 48, label (ws 31) = label (ws j) → (31 : Fin 48) = j := by decide
theorem ws_injaux_32 : ∀ j : Fin 48, label (ws 32) = label (ws j) → (32 : Fin 48) = j := by decide
theorem ws_injaux_33 : ∀ j : Fin 48, label (ws 33) = label (ws j) → (33 : Fin 48) = j := by decide
theorem ws_injaux_34 : ∀ j : Fin 48, label (ws 34) = label (ws j) → (34 : Fin 48) = j := by decide
theorem ws_injaux_35 : ∀ j : Fin 48, label (ws 35) = label (ws j) → (35 : Fin 48) = j := by decide
theorem ws_injaux_36 : ∀ j : Fin 48, label (ws 36) = label (ws j) → (36 : Fin 48) = j := by decide
theorem ws_injaux_37 : ∀ j : Fin 48, label (ws 37) = label (ws j) → (37 : Fin 48) = j := by decide
theorem ws_injaux_38 : ∀ j : Fin 48, label (ws 38) = label (ws j) → (38 : Fin 48) = j := by decide
theorem ws_injaux_39 : ∀ j : Fin 48, label (ws 39) = label (ws j) → (39 : Fin 48) = j := by decide
theorem ws_injaux_40 : ∀ j : Fin 48, label (ws 40) = label (ws j) → (40 : Fin 48) = j := by decide
theorem ws_injaux_41 : ∀ j : Fin 48, label (ws 41) = label (ws j) → (41 : Fin 48) = j := by decide
theorem ws_injaux_42 : ∀ j : Fin 48, label (ws 42) = label (ws j) → (42 : Fin 48) = j := by decide
theorem ws_injaux_43 : ∀ j : Fin 48, label (ws 43) = label (ws j) → (43 : Fin 48) = j := by decide
theorem ws_injaux_44 : ∀ j : Fin 48, label (ws 44) = label (ws j) → (44 : Fin 48) = j := by decide
theorem ws_injaux_45 : ∀ j : Fin 48, label (ws 45) = label (ws j) → (45 : Fin 48) = j := by decide
theorem ws_injaux_46 : ∀ j : Fin 48, label (ws 46) = label (ws j) → (46 : Fin 48) = j := by decide
theorem ws_injaux_47 : ∀ j : Fin 48, label (ws 47) = label (ws j) → (47 : Fin 48) = j := by decide
theorem ws_injaux : ∀ i : Fin 48, ∀ j : Fin 48, label (ws i) = label (ws j) → (i : Fin 48) = j := by
  intro i
  fin_cases i
  · exact ws_injaux_0
  · exact ws_injaux_1
  · exact ws_injaux_2
  · exact ws_injaux_3
  · exact ws_injaux_4
  · exact ws_injaux_5
  · exact ws_injaux_6
  · exact ws_injaux_7
  · exact ws_injaux_8
  · exact ws_injaux_9
  · exact ws_injaux_10
  · exact ws_injaux_11
  · exact ws_injaux_12
  · exact ws_injaux_13
  · exact ws_injaux_14
  · exact ws_injaux_15
  · exact ws_injaux_16
  · exact ws_injaux_17
  · exact ws_injaux_18
  · exact ws_injaux_19
  · exact ws_injaux_20
  · exact ws_injaux_21
  · exact ws_injaux_22
  · exact ws_injaux_23
  · exact ws_injaux_24
  · exact ws_injaux_25
  · exact ws_injaux_26
  · exact ws_injaux_27
  · exact ws_injaux_28
  · exact ws_injaux_29
  · exact ws_injaux_30
  · exact ws_injaux_31
  · exact ws_injaux_32
  · exact ws_injaux_33
  · exact ws_injaux_34
  · exact ws_injaux_35
  · exact ws_injaux_36
  · exact ws_injaux_37
  · exact ws_injaux_38
  · exact ws_injaux_39
  · exact ws_injaux_40
  · exact ws_injaux_41
  · exact ws_injaux_42
  · exact ws_injaux_43
  · exact ws_injaux_44
  · exact ws_injaux_45
  · exact ws_injaux_46
  · exact ws_injaux_47

theorem ws_inj : Function.Injective ws := by
  intro i j he
  exact ws_injaux i j (congrArg label he)
theorem us_grade : ∀ i : Fin 12, delta (us i) = 5 ∧ h (us i) = 1 := by decide
theorem us_injaux_0 : ∀ j : Fin 12, label (us 0) = label (us j) → (0 : Fin 12) = j := by decide
theorem us_injaux_1 : ∀ j : Fin 12, label (us 1) = label (us j) → (1 : Fin 12) = j := by decide
theorem us_injaux_2 : ∀ j : Fin 12, label (us 2) = label (us j) → (2 : Fin 12) = j := by decide
theorem us_injaux_3 : ∀ j : Fin 12, label (us 3) = label (us j) → (3 : Fin 12) = j := by decide
theorem us_injaux_4 : ∀ j : Fin 12, label (us 4) = label (us j) → (4 : Fin 12) = j := by decide
theorem us_injaux_5 : ∀ j : Fin 12, label (us 5) = label (us j) → (5 : Fin 12) = j := by decide
theorem us_injaux_6 : ∀ j : Fin 12, label (us 6) = label (us j) → (6 : Fin 12) = j := by decide
theorem us_injaux_7 : ∀ j : Fin 12, label (us 7) = label (us j) → (7 : Fin 12) = j := by decide
theorem us_injaux_8 : ∀ j : Fin 12, label (us 8) = label (us j) → (8 : Fin 12) = j := by decide
theorem us_injaux_9 : ∀ j : Fin 12, label (us 9) = label (us j) → (9 : Fin 12) = j := by decide
theorem us_injaux_10 : ∀ j : Fin 12, label (us 10) = label (us j) → (10 : Fin 12) = j := by decide
theorem us_injaux_11 : ∀ j : Fin 12, label (us 11) = label (us j) → (11 : Fin 12) = j := by decide
theorem us_injaux : ∀ i : Fin 12, ∀ j : Fin 12, label (us i) = label (us j) → (i : Fin 12) = j := by
  intro i
  fin_cases i
  · exact us_injaux_0
  · exact us_injaux_1
  · exact us_injaux_2
  · exact us_injaux_3
  · exact us_injaux_4
  · exact us_injaux_5
  · exact us_injaux_6
  · exact us_injaux_7
  · exact us_injaux_8
  · exact us_injaux_9
  · exact us_injaux_10
  · exact us_injaux_11

theorem us_inj : Function.Injective us := by
  intro i j he
  exact us_injaux i j (congrArg label he)
theorem coverage_labels_0 : ∀ j : Fin 16, valid ((0 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((0 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((0 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((0 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((0 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((0 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((0 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((0 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((0 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((0 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((0 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((0 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_1 : ∀ j : Fin 16, valid ((1 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((1 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((1 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((1 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((1 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((1 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((1 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((1 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((1 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((1 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((1 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((1 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_2 : ∀ j : Fin 16, valid ((2 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((2 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((2 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((2 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((2 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((2 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((2 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((2 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((2 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((2 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((2 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((2 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_3 : ∀ j : Fin 16, valid ((3 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((3 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((3 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((3 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((3 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((3 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((3 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((3 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((3 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((3 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((3 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((3 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_4 : ∀ j : Fin 16, valid ((4 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((4 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((4 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((4 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((4 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((4 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((4 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((4 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((4 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((4 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((4 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((4 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_5 : ∀ j : Fin 16, valid ((5 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((5 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((5 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((5 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((5 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((5 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((5 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((5 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((5 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((5 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((5 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((5 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_6 : ∀ j : Fin 16, valid ((6 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((6 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((6 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((6 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((6 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((6 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((6 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((6 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((6 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((6 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((6 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((6 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_7 : ∀ j : Fin 16, valid ((7 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((7 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((7 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((7 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((7 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((7 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((7 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((7 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((7 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((7 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((7 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((7 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_8 : ∀ j : Fin 16, valid ((8 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((8 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((8 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((8 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((8 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((8 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((8 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((8 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((8 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((8 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((8 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((8 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_9 : ∀ j : Fin 16, valid ((9 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((9 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((9 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((9 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((9 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((9 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((9 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((9 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((9 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((9 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((9 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((9 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_10 : ∀ j : Fin 16, valid ((10 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((10 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((10 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((10 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((10 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((10 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((10 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((10 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((10 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((10 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((10 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((10 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_11 : ∀ j : Fin 16, valid ((11 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((11 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((11 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((11 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((11 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((11 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((11 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((11 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((11 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((11 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((11 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((11 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_12 : ∀ j : Fin 16, valid ((12 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((12 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((12 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((12 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((12 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((12 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((12 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((12 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((12 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((12 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((12 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((12 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_13 : ∀ j : Fin 16, valid ((13 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((13 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((13 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((13 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((13 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((13 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((13 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((13 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((13 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((13 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((13 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((13 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_14 : ∀ j : Fin 16, valid ((14 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((14 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((14 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((14 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((14 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((14 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((14 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((14 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((14 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((14 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((14 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((14 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_15 : ∀ j : Fin 16, valid ((15 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((15 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((15 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((15 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((15 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((15 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((15 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((15 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((15 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((15 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((15 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((15 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_16 : ∀ j : Fin 16, valid ((16 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((16 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((16 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((16 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((16 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((16 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((16 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((16 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((16 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((16 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((16 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((16 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_17 : ∀ j : Fin 16, valid ((17 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((17 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((17 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((17 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((17 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((17 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((17 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((17 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((17 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((17 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((17 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((17 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_18 : ∀ j : Fin 16, valid ((18 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((18 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((18 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((18 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((18 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((18 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((18 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((18 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((18 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((18 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((18 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((18 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_19 : ∀ j : Fin 16, valid ((19 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((19 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((19 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((19 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((19 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((19 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((19 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((19 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((19 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((19 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((19 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((19 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_20 : ∀ j : Fin 16, valid ((20 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((20 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((20 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((20 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((20 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((20 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((20 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((20 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((20 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((20 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((20 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((20 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_21 : ∀ j : Fin 16, valid ((21 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((21 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((21 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((21 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((21 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((21 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((21 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((21 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((21 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((21 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((21 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((21 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_22 : ∀ j : Fin 16, valid ((22 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((22 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((22 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((22 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((22 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((22 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((22 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((22 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((22 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((22 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((22 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((22 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_23 : ∀ j : Fin 16, valid ((23 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((23 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((23 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((23 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((23 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((23 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((23 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((23 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((23 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((23 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((23 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((23 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_24 : ∀ j : Fin 16, valid ((24 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((24 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((24 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((24 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((24 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((24 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((24 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((24 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((24 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((24 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((24 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((24 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_25 : ∀ j : Fin 16, valid ((25 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((25 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((25 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((25 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((25 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((25 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((25 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((25 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((25 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((25 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((25 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((25 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_26 : ∀ j : Fin 16, valid ((26 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((26 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((26 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((26 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((26 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((26 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((26 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((26 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((26 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((26 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((26 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((26 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_27 : ∀ j : Fin 16, valid ((27 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((27 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((27 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((27 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((27 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((27 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((27 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((27 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((27 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((27 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((27 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((27 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_28 : ∀ j : Fin 16, valid ((28 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((28 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((28 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((28 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((28 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((28 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((28 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((28 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((28 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((28 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((28 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((28 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_29 : ∀ j : Fin 16, valid ((29 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((29 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((29 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((29 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((29 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((29 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((29 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((29 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((29 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((29 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((29 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((29 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_30 : ∀ j : Fin 16, valid ((30 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((30 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((30 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((30 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((30 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((30 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((30 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((30 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((30 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((30 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((30 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((30 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_31 : ∀ j : Fin 16, valid ((31 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((31 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((31 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((31 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((31 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((31 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((31 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((31 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((31 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((31 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((31 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((31 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_32 : ∀ j : Fin 16, valid ((32 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((32 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((32 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((32 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((32 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((32 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((32 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((32 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((32 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((32 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((32 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((32 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_33 : ∀ j : Fin 16, valid ((33 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((33 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((33 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((33 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((33 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((33 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((33 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((33 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((33 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((33 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((33 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((33 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_34 : ∀ j : Fin 16, valid ((34 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((34 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((34 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((34 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((34 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((34 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((34 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((34 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((34 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((34 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((34 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((34 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_35 : ∀ j : Fin 16, valid ((35 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((35 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((35 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((35 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((35 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((35 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((35 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((35 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((35 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((35 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((35 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((35 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_36 : ∀ j : Fin 16, valid ((36 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((36 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((36 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((36 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((36 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((36 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((36 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((36 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((36 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((36 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((36 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((36 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_37 : ∀ j : Fin 16, valid ((37 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((37 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((37 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((37 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((37 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((37 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((37 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((37 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((37 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((37 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((37 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((37 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_38 : ∀ j : Fin 16, valid ((38 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((38 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((38 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((38 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((38 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((38 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((38 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((38 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((38 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((38 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((38 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((38 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_39 : ∀ j : Fin 16, valid ((39 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((39 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((39 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((39 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((39 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((39 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((39 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((39 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((39 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((39 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((39 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((39 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_40 : ∀ j : Fin 16, valid ((40 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((40 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((40 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((40 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((40 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((40 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((40 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((40 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((40 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((40 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((40 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((40 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_41 : ∀ j : Fin 16, valid ((41 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((41 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((41 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((41 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((41 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((41 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((41 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((41 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((41 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((41 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((41 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((41 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_42 : ∀ j : Fin 16, valid ((42 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((42 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((42 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((42 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((42 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((42 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((42 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((42 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((42 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((42 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((42 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((42 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_43 : ∀ j : Fin 16, valid ((43 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((43 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((43 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((43 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((43 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((43 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((43 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((43 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((43 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((43 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((43 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((43 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_44 : ∀ j : Fin 16, valid ((44 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((44 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((44 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((44 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((44 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((44 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((44 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((44 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((44 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((44 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((44 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((44 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_45 : ∀ j : Fin 16, valid ((45 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((45 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((45 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((45 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((45 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((45 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((45 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((45 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((45 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((45 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((45 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((45 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_46 : ∀ j : Fin 16, valid ((46 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((46 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((46 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((46 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((46 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((46 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((46 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((46 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((46 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((46 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((46 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((46 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_47 : ∀ j : Fin 16, valid ((47 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((47 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((47 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((47 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((47 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((47 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((47 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((47 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((47 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((47 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((47 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((47 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_48 : ∀ j : Fin 16, valid ((48 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((48 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((48 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((48 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((48 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((48 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((48 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((48 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((48 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((48 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((48 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((48 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_49 : ∀ j : Fin 16, valid ((49 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((49 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((49 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((49 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((49 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((49 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((49 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((49 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((49 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((49 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((49 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((49 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_50 : ∀ j : Fin 16, valid ((50 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((50 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((50 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((50 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((50 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((50 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((50 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((50 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((50 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((50 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((50 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((50 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_51 : ∀ j : Fin 16, valid ((51 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((51 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((51 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((51 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((51 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((51 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((51 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((51 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((51 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((51 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((51 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((51 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_52 : ∀ j : Fin 16, valid ((52 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((52 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((52 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((52 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((52 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((52 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((52 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((52 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((52 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((52 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((52 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((52 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_53 : ∀ j : Fin 16, valid ((53 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((53 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((53 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((53 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((53 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((53 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((53 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((53 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((53 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((53 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((53 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((53 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_54 : ∀ j : Fin 16, valid ((54 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((54 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((54 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((54 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((54 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((54 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((54 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((54 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((54 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((54 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((54 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((54 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_55 : ∀ j : Fin 16, valid ((55 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((55 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((55 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((55 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((55 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((55 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((55 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((55 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((55 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((55 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((55 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((55 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_56 : ∀ j : Fin 16, valid ((56 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((56 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((56 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((56 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((56 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((56 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((56 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((56 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((56 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((56 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((56 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((56 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_57 : ∀ j : Fin 16, valid ((57 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((57 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((57 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((57 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((57 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((57 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((57 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((57 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((57 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((57 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((57 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((57 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_58 : ∀ j : Fin 16, valid ((58 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((58 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((58 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((58 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((58 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((58 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((58 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((58 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((58 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((58 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((58 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((58 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_59 : ∀ j : Fin 16, valid ((59 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((59 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((59 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((59 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((59 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((59 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((59 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((59 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((59 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((59 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((59 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((59 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_60 : ∀ j : Fin 16, valid ((60 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((60 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((60 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((60 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((60 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((60 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((60 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((60 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((60 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((60 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((60 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((60 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_61 : ∀ j : Fin 16, valid ((61 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((61 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((61 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((61 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((61 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((61 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((61 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((61 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((61 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((61 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((61 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((61 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_62 : ∀ j : Fin 16, valid ((62 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((62 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((62 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((62 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((62 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((62 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((62 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((62 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((62 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((62 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((62 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((62 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels_63 : ∀ j : Fin 16, valid ((63 : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((63 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((63 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((63 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((63 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((63 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((63 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((63 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((63 : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((63 : Fin 64).val, (j : Fin 16).val) - 2 * (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((63 : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((63 : Fin 64).val, (j : Fin 16).val)) := by decide
theorem coverage_labels : ∀ i : Fin 64, ∀ j : Fin 16, valid ((i : Fin 64).val, (j : Fin 16).val) = true → (quantumDegree ((i : Fin 64).val, (j : Fin 16).val) - 2 * (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 2 → ∃ k : Fin 27, label (xs k) = ((i : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((i : Fin 64).val, (j : Fin 16).val) - 2 * (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 26, label (ys k) = ((i : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((i : Fin 64).val, (j : Fin 16).val) - 2 * (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 ∧ (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 4 → ∃ k : Fin 33, label (zs k) = ((i : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((i : Fin 64).val, (j : Fin 16).val) - 2 * (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 ∧ (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 3 → ∃ k : Fin 48, label (ws k) = ((i : Fin 64).val, (j : Fin 16).val)) ∧ (quantumDegree ((i : Fin 64).val, (j : Fin 16).val) - 2 * (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 5 ∧ (height ((i : Fin 64).val, (j : Fin 16).val).1 : ℤ) = 1 → ∃ k : Fin 12, label (us k) = ((i : Fin 64).val, (j : Fin 16).val)) := by
  intro i
  fin_cases i
  · exact coverage_labels_0
  · exact coverage_labels_1
  · exact coverage_labels_2
  · exact coverage_labels_3
  · exact coverage_labels_4
  · exact coverage_labels_5
  · exact coverage_labels_6
  · exact coverage_labels_7
  · exact coverage_labels_8
  · exact coverage_labels_9
  · exact coverage_labels_10
  · exact coverage_labels_11
  · exact coverage_labels_12
  · exact coverage_labels_13
  · exact coverage_labels_14
  · exact coverage_labels_15
  · exact coverage_labels_16
  · exact coverage_labels_17
  · exact coverage_labels_18
  · exact coverage_labels_19
  · exact coverage_labels_20
  · exact coverage_labels_21
  · exact coverage_labels_22
  · exact coverage_labels_23
  · exact coverage_labels_24
  · exact coverage_labels_25
  · exact coverage_labels_26
  · exact coverage_labels_27
  · exact coverage_labels_28
  · exact coverage_labels_29
  · exact coverage_labels_30
  · exact coverage_labels_31
  · exact coverage_labels_32
  · exact coverage_labels_33
  · exact coverage_labels_34
  · exact coverage_labels_35
  · exact coverage_labels_36
  · exact coverage_labels_37
  · exact coverage_labels_38
  · exact coverage_labels_39
  · exact coverage_labels_40
  · exact coverage_labels_41
  · exact coverage_labels_42
  · exact coverage_labels_43
  · exact coverage_labels_44
  · exact coverage_labels_45
  · exact coverage_labels_46
  · exact coverage_labels_47
  · exact coverage_labels_48
  · exact coverage_labels_49
  · exact coverage_labels_50
  · exact coverage_labels_51
  · exact coverage_labels_52
  · exact coverage_labels_53
  · exact coverage_labels_54
  · exact coverage_labels_55
  · exact coverage_labels_56
  · exact coverage_labels_57
  · exact coverage_labels_58
  · exact coverage_labels_59
  · exact coverage_labels_60
  · exact coverage_labels_61
  · exact coverage_labels_62
  · exact coverage_labels_63

theorem label_inj : Function.Injective label := by
  intro a b hab
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst hab)
  · exact Fin.ext (congrArg Prod.snd hab)
theorem xs_cover (a : Generator) (ha : delta a = 3 ∧ h a = 2) : ∃ i, xs i = a := by
  obtain ⟨⟨I,j⟩,hv⟩ := a
  have hh := (coverage_labels I j hv).1
  obtain ⟨i,hi⟩ := hh ha
  exact ⟨i, label_inj hi⟩
theorem ys_cover (a : Generator) (ha : delta a = 1 ∧ h a = 3) : ∃ i, ys i = a := by
  obtain ⟨⟨I,j⟩,hv⟩ := a
  have hh := (coverage_labels I j hv).2.1
  obtain ⟨i,hi⟩ := hh ha
  exact ⟨i, label_inj hi⟩
theorem zs_cover (a : Generator) (ha : delta a = 1 ∧ h a = 4) : ∃ i, zs i = a := by
  obtain ⟨⟨I,j⟩,hv⟩ := a
  have hh := (coverage_labels I j hv).2.2.1
  obtain ⟨i,hi⟩ := hh ha
  exact ⟨i, label_inj hi⟩
theorem ws_cover (a : Generator) (ha : delta a = 3 ∧ h a = 3) : ∃ i, ws i = a := by
  obtain ⟨⟨I,j⟩,hv⟩ := a
  have hh := (coverage_labels I j hv).2.2.2.1
  obtain ⟨i,hi⟩ := hh ha
  exact ⟨i, label_inj hi⟩
theorem us_cover (a : Generator) (ha : delta a = 5 ∧ h a = 1) : ∃ i, us i = a := by
  obtain ⟨⟨I,j⟩,hv⟩ := a
  have hh := (coverage_labels I j hv).2.2.2.2
  obtain ⟨i,hi⟩ := hh ha
  exact ⟨i, label_inj hi⟩
def P : Matrix (Fin 12) (Fin 27) (ZMod 2) := fun i j => if ((![266240, 4096, 1048576, 2097152, 4259840, 65536, 16777216, 33554432, 67108864, 0, 0, 0] : Fin 12 → ℕ) i).testBit j.val then 1 else 0

def R : Matrix (Fin 27) (Fin 26) (ZMod 2) := fun i j => if ((![8192, 378206, 16640, 256, 369759, 65536, 74847, 319502, 376844, 81924, 378142, 4194304, 0, 4580622, 377918, 4211072, 0, 4505886, 0, 336991, 0, 0, 0, 246865, 0, 0, 0] : Fin 27 → ℕ) i).testBit j.val then 1 else 0

def T : Matrix (Fin 27) (Fin 1) (ZMod 2) := fun i j => if ((![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0] : Fin 27 → ℕ) i).testBit j.val then 1 else 0

def F : Matrix (Fin 1) (Fin 33) (ZMod 2) := fun i j => if ((![3672330890] : Fin 1 → ℕ) i).testBit j.val then 1 else 0

def L : Matrix (Fin 1) (Fin 27) (ZMod 2) := fun i j => if ((![35857544] : Fin 1 → ℕ) i).testBit j.val then 1 else 0

def v0 : Fin 27 → ZMod 2 := fun i => if (78713234 : ℕ).testBit i.val then 1 else 0
theorem F_A1aux_0 : ∀ j : Fin 48, (F * A1) 0 j = ((0 : Matrix (Fin 1) (Fin 48) (ZMod 2))) 0 j := by
  intro j
  fin_cases j <;> decide
theorem F_A1aux : ∀ i : Fin 1, ∀ j : Fin 48, (F * A1) i j = ((0 : Matrix (Fin 1) (Fin 48) (ZMod 2))) i j := by
  intro i
  fin_cases i
  · exact F_A1aux_0

theorem F_A1 : F * A1 = (0 : Matrix (Fin 1) (Fin 48) (ZMod 2)) := Matrix.ext F_A1aux
theorem F_D2aux_0 : ∀ j : Fin 27, (F * D2) 0 j = (L) 0 j := by
  intro j
  fin_cases j <;> decide
theorem F_D2aux : ∀ i : Fin 1, ∀ j : Fin 27, (F * D2) i j = (L) i j := by
  intro i
  fin_cases i
  · exact F_D2aux_0

theorem F_D2 : F * D2 = L := Matrix.ext F_D2aux
theorem L_B1aux_0 : ∀ j : Fin 12, (L * B1) 0 j = ((0 : Matrix (Fin 1) (Fin 12) (ZMod 2))) 0 j := by decide
theorem L_B1aux : ∀ i : Fin 1, ∀ j : Fin 12, (L * B1) i j = ((0 : Matrix (Fin 1) (Fin 12) (ZMod 2))) i j := by
  intro i
  fin_cases i
  · exact L_B1aux_0

theorem L_B1 : L * B1 = (0 : Matrix (Fin 1) (Fin 12) (ZMod 2)) := Matrix.ext L_B1aux
theorem identity_certaux_0 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 0 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 0 j := by decide
theorem identity_certaux_1 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 1 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 1 j := by decide
theorem identity_certaux_2 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 2 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 2 j := by decide
theorem identity_certaux_3 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 3 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 3 j := by decide
theorem identity_certaux_4 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 4 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 4 j := by decide
theorem identity_certaux_5 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 5 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 5 j := by decide
theorem identity_certaux_6 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 6 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 6 j := by decide
theorem identity_certaux_7 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 7 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 7 j := by decide
theorem identity_certaux_8 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 8 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 8 j := by decide
theorem identity_certaux_9 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 9 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 9 j := by decide
theorem identity_certaux_10 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 10 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 10 j := by decide
theorem identity_certaux_11 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 11 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 11 j := by decide
theorem identity_certaux_12 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 12 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 12 j := by decide
theorem identity_certaux_13 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 13 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 13 j := by decide
theorem identity_certaux_14 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 14 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 14 j := by decide
theorem identity_certaux_15 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 15 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 15 j := by decide
theorem identity_certaux_16 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 16 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 16 j := by decide
theorem identity_certaux_17 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 17 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 17 j := by decide
theorem identity_certaux_18 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 18 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 18 j := by decide
theorem identity_certaux_19 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 19 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 19 j := by decide
theorem identity_certaux_20 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 20 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 20 j := by decide
theorem identity_certaux_21 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 21 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 21 j := by decide
theorem identity_certaux_22 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 22 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 22 j := by decide
theorem identity_certaux_23 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 23 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 23 j := by decide
theorem identity_certaux_24 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 24 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 24 j := by decide
theorem identity_certaux_25 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 25 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 25 j := by decide
theorem identity_certaux_26 : ∀ j : Fin 27, (B1 * P + R * D1 + T * L) 26 j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) 26 j := by decide
theorem identity_certaux : ∀ i : Fin 27, ∀ j : Fin 27, (B1 * P + R * D1 + T * L) i j = ((1 : Matrix (Fin 27) (Fin 27) (ZMod 2))) i j := by
  intro i
  fin_cases i
  · exact identity_certaux_0
  · exact identity_certaux_1
  · exact identity_certaux_2
  · exact identity_certaux_3
  · exact identity_certaux_4
  · exact identity_certaux_5
  · exact identity_certaux_6
  · exact identity_certaux_7
  · exact identity_certaux_8
  · exact identity_certaux_9
  · exact identity_certaux_10
  · exact identity_certaux_11
  · exact identity_certaux_12
  · exact identity_certaux_13
  · exact identity_certaux_14
  · exact identity_certaux_15
  · exact identity_certaux_16
  · exact identity_certaux_17
  · exact identity_certaux_18
  · exact identity_certaux_19
  · exact identity_certaux_20
  · exact identity_certaux_21
  · exact identity_certaux_22
  · exact identity_certaux_23
  · exact identity_certaux_24
  · exact identity_certaux_25
  · exact identity_certaux_26

theorem identity_cert : B1 * P + R * D1 + T * L = (1 : Matrix (Fin 27) (Fin 27) (ZMod 2)) := Matrix.ext identity_certaux
theorem v0_cycle : D1 *ᵥ v0 = 0 := by
  funext i
  fin_cases i <;> decide
theorem v0_nonzero : L *ᵥ v0 ≠ 0 := by
  intro he
  have hh := congrFun he 0
  have ha : (L *ᵥ v0) 0 = 1 := by decide
  rw [ha] at hh
  exact one_ne_zero hh
end OMA.Aux_mo_404473

namespace OMA.Aux_mo_404473
open OMA.S_mo_404473 OMA.S_mo_404473.TorusLink Matrix

theorem basis_mem_grade (a : Generator) : basisVector a ∈ grading (delta a) (h a) := by
  classical
  intro b hb
  have hne : b ≠ a := by
    intro he
    subst b
    exact hb ⟨rfl,rfl⟩
  simp [basisVector, hne]

theorem basis_expansion (x : Space) : x = ∑ a : Generator, x a • basisVector a := by
  classical
  funext b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp [basisVector]
  · intro c _ hc
    have hne : b ≠ c := Ne.symm hc
    simp [basisVector, hne]
  · simp

theorem hom_support (δ p : ℤ) :
    homological grading δ p = supported (fun a => delta a = δ ∧ p ≤ h a) := by
  classical
  apply le_antisymm
  · apply iSup_le fun j => iSup_le fun hj => ?_
    intro x hx b hb
    exact hx b (fun h => hb ⟨h.1, h.2 ▸ hj⟩)
  · intro x hx
    rw [basis_expansion x]
    apply Submodule.sum_mem
    intro a _
    by_cases ha : delta a = δ ∧ p ≤ h a
    · apply Submodule.smul_mem
      apply Submodule.mem_iSup_of_mem (h a)
      apply Submodule.mem_iSup_of_mem ha.2
      rw [← ha.1]
      exact basis_mem_grade a
    · rw [hx a ha, zero_smul]
      exact Submodule.zero_mem _

def coords {n : ℕ} (f : Fin n → Generator) (x : Space) : Fin n → ZMod 2 :=
  fun i => x (f i)

noncomputable def liftVec {n : ℕ} (f : Fin n → Generator) (v : Fin n → ZMod 2) : Space :=
  ∑ i, v i • basisVector (f i)

theorem lift_out {n : ℕ} (f : Fin n → Generator) (v : Fin n → ZMod 2)
    (a : Generator) (ha : ∀ i, a ≠ f i) : liftVec f v a = 0 := by
  classical
  rw [liftVec, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [basisVector, ha i]

theorem lift_in {n : ℕ} (f : Fin n → Generator) (hf : Function.Injective f)
    (v : Fin n → ZMod 2) (i : Fin n) : liftVec f v (f i) = v i := by
  classical
  rw [liftVec, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hj
    have hh : f i ≠ f j := fun he => hj (hf he).symm
    simp [basisVector, hh]
  · simp

theorem lift_grade {n : ℕ} (f : Fin n → Generator) (δ p : ℤ)
    (hf : ∀ i, delta (f i) = δ ∧ h (f i) = p) (v : Fin n → ZMod 2) :
    liftVec f v ∈ grading δ p := by
  intro a ha
  apply lift_out
  intro i he
  exact ha (he.symm ▸ hf i)

theorem lift_hom {n : ℕ} (f : Fin n → Generator) (δ p : ℤ)
    (hf : ∀ i, delta (f i) = δ ∧ h (f i) = p) (v : Fin n → ZMod 2) :
    liftVec f v ∈ homological grading δ p := by
  apply Submodule.mem_iSup_of_mem p
  apply Submodule.mem_iSup_of_mem (le_refl p)
  exact lift_grade f δ p hf v

theorem tail_mem {n : ℕ} (f : Fin n → Generator) (δ p : ℤ)
    (hf : ∀ i, delta (f i) = δ ∧ h (f i) = p) (hi : Function.Injective f)
    (hc : ∀ a, delta a = δ ∧ h a = p → ∃ i, f i = a)
    (x : Space) (hx : x ∈ homological grading δ p) :
    x - liftVec f (coords f x) ∈ homological grading δ (p+1) := by
  rw [hom_support] at hx ⊢
  intro a ha
  change x a - liftVec f (coords f x) a = 0
  by_cases hh : delta a = δ ∧ h a = p
  · obtain ⟨i,rfl⟩ := hc a hh
    rw [lift_in f hi]
    exact sub_self _
  · have h0 : x a = 0 := hx a (by
      intro hh'
      apply hh
      exact ⟨hh'.1, by by_contra hn; exact ha ⟨hh'.1, by omega⟩⟩)
    rw [h0, lift_out f _ a (fun i he => hh (he.symm ▸ hf i)), sub_zero]

theorem coords_zero {n : ℕ} (f : Fin n → Generator) (δ p q : ℤ)
    (hf : ∀ i, delta (f i) = δ ∧ h (f i) = q) (hq : q < p)
    (x : Space) (hx : x ∈ homological grading δ p) : coords f x = 0 := by
  rw [hom_support] at hx
  funext i
  exact hx (f i) (fun hh => by have := (hf i).2; omega)

theorem d_lift_coords {n m : ℕ} (f : Fin n → Generator) (g : Fin m → Generator)
    (δ p : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hf : ∀ i, delta (f i) = δ ∧ h (f i) = p)
    (hg : ∀ i, delta (g i) = δ-2 ∧ h (g i) = p+k)
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (hM : ∀ i j, coefficient k (label (f i)) (label (g j)) = M j i)
    (d : S_mo_404473.Differential Space) (hd : FirstTwo d) (v : Fin n → ZMod 2) :
    coords g (d (liftVec f v)) = M *ᵥ v := by
  funext j
  simp only [coords, liftVec, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_apply, dotProduct, Matrix.row]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd k hk (f i) (g j) (by rw [(hf i).2, (hg j).2])
    (by rw [(hf i).1, (hg j).1]), hM]
  exact mul_comm _ _

theorem coords_add {n : ℕ} (f : Fin n → Generator) (x y : Space) :
    coords f (x+y) = coords f x + coords f y := rfl

theorem coords_sub {n : ℕ} (f : Fin n → Generator) (x y : Space) :
    coords f (x-y) = coords f x - coords f y := rfl

theorem d_coords_first {n m : ℕ} (f : Fin n → Generator) (g : Fin m → Generator)
    (δ p : ℤ)
    (hf : ∀ i, delta (f i) = δ ∧ h (f i) = p)
    (hi : Function.Injective f)
    (hc : ∀ a, delta a = δ ∧ h a = p → ∃ i, f i = a)
    (hg : ∀ i, delta (g i) = δ-2 ∧ h (g i) = p+1)
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (hM : ∀ i j, coefficient 1 (label (f i)) (label (g j)) = M j i)
    (d : S_mo_404473.Differential Space) (hd : FirstTwo d)
    (hdg : ∀ δ p, grading δ p ≤ (homological grading (δ-2) (p+1)).comap d)
    (x : Space) (hx : x ∈ homological grading δ p) :
    coords g (d x) = M *ᵥ coords f x := by
  have ht := tail_mem f δ p hf hi hc x hx
  have hdt := hfilt grading d hdg δ (p+1) ht
  have hz := coords_zero g (δ-2) (p+1+1) (p+1) hg (by omega) _ hdt
  rw [map_sub, coords_sub,
    d_lift_coords f g δ p 1 (Or.inl rfl) hf (by simpa using hg) M hM d hd] at hz
  exact sub_eq_zero.mp hz

theorem d_coords_second {n m l : ℕ} (f : Fin n → Generator) (g : Fin m → Generator)
    (e : Fin l → Generator) (δ p : ℤ)
    (hf : ∀ i, delta (f i) = δ ∧ h (f i) = p)
    (hi : Function.Injective f)
    (hc : ∀ a, delta a = δ ∧ h a = p → ∃ i, f i = a)
    (he : ∀ i, delta (e i) = δ ∧ h (e i) = p+1)
    (hei : Function.Injective e)
    (hec : ∀ a, delta a = δ ∧ h a = p+1 → ∃ i, e i = a)
    (hg : ∀ i, delta (g i) = δ-2 ∧ h (g i) = p+2)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (N : Matrix (Fin m) (Fin l) (ZMod 2))
    (hM : ∀ i j, coefficient 2 (label (f i)) (label (g j)) = M j i)
    (hN : ∀ i j, coefficient 1 (label (e i)) (label (g j)) = N j i)
    (d : S_mo_404473.Differential Space) (hd : FirstTwo d)
    (hdg : ∀ δ p, grading δ p ≤ (homological grading (δ-2) (p+1)).comap d)
    (x : Space) (hx : x ∈ homological grading δ p) :
    coords g (d x) = M *ᵥ coords f x + N *ᵥ coords e x := by
  have ht := tail_mem f δ p hf hi hc x hx
  have ht2 := tail_mem e δ (p+1) he hei hec _ ht
  have hdt := hfilt grading d hdg δ (p+1+1) ht2
  have hz := coords_zero g (δ-2) (p+1+1+1) (p+2) hg (by omega) _ hdt
  have hfe : coords e (liftVec f (coords f x)) = 0 := by
    funext i
    apply lift_out
    intro j hh
    have h1 := (hf j).2
    have h2 := (he i).2
    rw [hh, h1] at h2
    omega
  rw [map_sub, map_sub, coords_sub, coords_sub,
    d_lift_coords f g δ p 2 (Or.inr rfl) hf (by simpa using hg) M hM d hd,
    d_lift_coords e g δ (p+1) 1 (Or.inl rfl) he
      (fun i => ⟨(hg i).1, by rw [(hg i).2]; norm_num; ring⟩) N hN d hd,
    coords_sub, hfe, sub_zero] at hz
  exact sub_eq_zero.mp (by simpa only [sub_sub] using hz)

end OMA.Aux_mo_404473

namespace OMA.Aux_mo_404473
open OMA.S_mo_404473 OMA.S_mo_404473.TorusLink Matrix

theorem raise_mem {n : ℕ} (f : Fin n → Generator) (δ p : ℤ)
    (hc : ∀ a, delta a = δ ∧ h a = p → ∃ i, f i = a)
    (x : Space) (hx : x ∈ homological grading δ p) (hz : coords f x = 0) :
    x ∈ homological grading δ (p+1) := by
  rw [hom_support] at hx ⊢
  intro a ha
  by_cases hh : delta a = δ ∧ h a = p
  · obtain ⟨i, rfl⟩ := hc a hh
    exact congrFun hz i
  · apply hx
    intro h'
    apply hh
    exact ⟨h'.1, by by_contra hn; exact ha ⟨h'.1, by omega⟩⟩

theorem h2_nonzero (d : S_mo_404473.Differential Space)
    (hg : ∀ δ p, grading δ p ≤ (homological grading (δ-2) (p+1)).comap d)
    (hd : FirstTwo d) :
    ∃ a : (page (homological grading) d 3 2 2).Page, a ≠ 0 := by
  classical
  let x := liftVec xs v0
  have hx : x ∈ homological grading 3 2 := lift_hom xs 3 2 xs_grade v0
  have hcx : coords xs x = v0 := funext (lift_in xs xs_inj v0)
  have hdx : d x ∈ homological grading 1 3 := hfilt grading d hg 3 2 hx
  have hdy : coords ys (d x) = 0 := by
    rw [d_coords_first xs ys 3 2 xs_grade xs_inj xs_cover ys_grade D1 D1check d hd hg x hx,
      hcx, v0_cycle]
  have hd4 : d x ∈ homological grading 1 4 := raise_mem ys 1 3 ys_cover _ hdx hdy
  let a : (page (homological grading) d 3 2 2).cycles := ⟨x, ⟨hx,hd4⟩⟩
  refine ⟨Submodule.Quotient.mk a, ?_⟩
  intro ha
  have hb := (Submodule.Quotient.mk_eq_zero _).mp ha
  change x ∈ (page (homological grading) d 3 2 2).boundaries at hb
  have hb' : x ∈ (homological grading 3 3 ⊓ (homological grading 1 4).comap d) ⊔
      ((homological grading 5 1 ⊓ (homological grading 3 2).comap d).map d) := hb
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hb'
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
  have hy0 := coords_zero xs 3 3 2 xs_grade (by omega) y hy.1
  have hz1 := d_coords_first us xs 5 1 us_grade us_inj us_cover xs_grade B1 B1check d hd hg w hw.1
  have hv : v0 = B1 *ᵥ coords us w := by
    rw [← hcx, ← he, coords_add, hy0, zero_add, hz1]
  apply v0_nonzero
  rw [hv, Matrix.mulVec_mulVec, L_B1, Matrix.zero_mulVec]

theorem h3_zero (d : S_mo_404473.Differential Space) (hdd : ∀ x, d (d x) = 0)
    (hg : ∀ δ p, grading δ p ≤ (homological grading (δ-2) (p+1)).comap d)
    (hd : FirstTwo d) :
    ∀ a : (page (homological grading) d 3 2 3).Page, a = 0 := by
  intro a
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let x : Space := b.val
  have hx : x ∈ homological grading 3 2 := b.property.1
  have hdx : d x ∈ homological grading 1 5 := b.property.2
  have h1 : D1 *ᵥ coords xs x = 0 := by
    rw [← d_coords_first xs ys 3 2 xs_grade xs_inj xs_cover ys_grade D1 D1check d hd hg x hx]
    exact coords_zero ys 1 5 3 ys_grade (by omega) _ hdx
  have h2 : D2 *ᵥ coords xs x + A1 *ᵥ coords ws x = 0 := by
    rw [← d_coords_second xs zs ws 3 2 xs_grade xs_inj xs_cover ws_grade ws_inj ws_cover zs_grade
      D2 A1 D2check A1check d hd hg x hx]
    exact coords_zero zs 1 5 4 zs_grade (by omega) _ hdx
  have hL : L *ᵥ coords xs x = 0 := by
    have hh := congrArg (fun v => F *ᵥ v) h2
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, F_D2, F_A1, Matrix.zero_mulVec,
      Matrix.mulVec_zero, add_zero] using hh
  have hB : B1 *ᵥ (P *ᵥ coords xs x) = coords xs x := by
    have hh := congrArg (fun M : Matrix (Fin 27) (Fin 27) (ZMod 2) => M *ᵥ coords xs x) identity_cert
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h1, hL, Matrix.mulVec_zero, add_zero,
      Matrix.one_mulVec] using hh
  let y := liftVec us (P *ᵥ coords xs x)
  have hy : y ∈ homological grading 5 1 := lift_hom us 5 1 us_grade _
  have hdy : d y ∈ homological grading 3 2 := hfilt grading d hg 5 1 hy
  have hby : coords xs (d y) = coords xs x := by
    rw [d_coords_first us xs 5 1 us_grade us_inj us_cover xs_grade B1 B1check d hd hg y hy]
    have hcy : coords us y = P *ᵥ coords xs x := funext (lift_in us us_inj _)
    rw [hcy, hB]
  have hxy : x - d y ∈ homological grading 3 2 := Submodule.sub_mem _ hx hdy
  have hr : x - d y ∈ homological grading 3 3 :=
    raise_mem xs 3 2 xs_cover _ hxy (by rw [coords_sub, hby, sub_self])
  have hdr : d (x - d y) ∈ homological grading 1 5 := by
    rw [map_sub, hdd, sub_zero]
    exact hdx
  change x ∈ (page (homological grading) d 3 2 3).boundaries
  apply Submodule.mem_sup.mpr
  refine ⟨x - d y, ⟨hr,hdr⟩, d y, ?_, sub_add_cancel _ _⟩
  apply Submodule.mem_map.mpr
  refine ⟨y, ⟨hanti grading 5 (by norm_num : (0:ℤ) ≤ 1) hy,hdy⟩,rfl⟩

theorem torus : TorusLinkComparison := by
  constructor
  · decide
  · intro d hdd hg hd
    unfold RefutesShift
    dsimp only
    rw [show page (quantum grading) d 3 7 2 = page (homological grading) d 3 2 2 from
      page_qeven grading d 3 2 1]
    rintro ⟨e⟩
    obtain ⟨a,ha⟩ := h2_nonzero d hg hd
    have he := h3_zero d hdd hg hd (e a)
    apply ha
    apply e.injective
    simpa using he

end OMA.Aux_mo_404473

theorem OMA.solution : type_of% @OMA.S_mo_404473.main := by
  exact ⟨OMA.Aux_mo_404473.general, OMA.Aux_mo_404473.torus⟩
