import OMAStatements.S_mo_139418
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup

open OMA.S_mo_139418

namespace OMA.P_mo_139418

section PathLemmas

def qpathHeadArrow? {Q : FinQuiver} {u v : Fin Q.numVerts} :
    QPath Q u v → Option (Fin Q.numArrows)
  | .nil _ => none
  | .cons a _ => some a

def quiverPathHeadArrow? {Q : FinQuiver} (p : QuiverPath Q) : Option (Fin Q.numArrows) :=
  qpathHeadArrow? p.path

def qpathTail? {Q : FinQuiver} {u v : Fin Q.numVerts} : QPath Q u v → Option (QuiverPath Q)
  | .nil _ => none
  | .cons a q => some ⟨u, Q.src a, q⟩

def quiverPathTail? {Q : FinQuiver} (p : QuiverPath Q) : Option (QuiverPath Q) :=
  qpathTail? p.path

lemma quiverPathTail?_cons {Q : FinQuiver} (q : QuiverPath Q) (a : Fin Q.numArrows)
    (h : Q.src a = q.tgt) :
    quiverPathTail? (⟨q.src, Q.tgt a, .cons a (h ▸ q.path)⟩ : QuiverPath Q) = some q := by
  rcases q with ⟨s, t, qp⟩
  dsimp at h
  subst h
  simp [quiverPathTail?, qpathTail?]

lemma qpath_eq_nil {Q : FinQuiver} {u v : Fin Q.numVerts}
    (p : QPath Q u v) (hp : p.length = 0) :
    ∃ h : u = v, HEq p (QPath.nil v) := by
  cases p with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons a q => simp [QPath.length] at hp

lemma qpath_eq_cons_nil {Q : FinQuiver} {u v : Fin Q.numVerts}
    (p : QPath Q u v) (hp : p.length = 1) :
    ∃ (a : Fin Q.numArrows) (hu : u = Q.src a) (hv : v = Q.tgt a),
      HEq p (QPath.cons a (QPath.nil (Q.src a))) := by
  cases p with
  | nil => simp [QPath.length] at hp
  | cons a q =>
      have hq0 : q.length = 0 := by
        simp [QPath.length] at hp
        omega
      obtain ⟨hu, hq⟩ := qpath_eq_nil q hq0
      subst hu
      cases hq
      exact ⟨a, rfl, rfl, HEq.rfl⟩

lemma qpath_cast_length {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (h : v = w) (p : QPath Q u v) : (h ▸ p).length = p.length := by
  subst h
  rfl

lemma qpath_comp_length {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : QPath Q v w) (q : QPath Q u v) :
    (p.comp q).length = p.length + q.length := by
  induction p with
  | nil => simp [QPath.comp, QPath.length]
  | cons a p ih => simp [QPath.comp, QPath.length, ih, Nat.add_right_comm, Nat.add_assoc]

lemma qpath_comp_nil_right {Q : FinQuiver} {u v : Fin Q.numVerts}
    (p : QPath Q u v) : p.comp (.nil u) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [QPath.comp, ih]

def qComp {Q : FinQuiver} (p q : QuiverPath Q) (h : p.src = q.tgt) : QuiverPath Q :=
  ⟨q.src, p.tgt, p.path.comp (h ▸ q.path)⟩

lemma qComp_length {Q : FinQuiver} (p q : QuiverPath Q) (h : p.src = q.tgt) :
    (qComp p q h).path.length = p.path.length + q.path.length := by
  simp [qComp, qpath_comp_length, qpath_cast_length]

lemma qComp_nil_right {Q : FinQuiver} (p : QuiverPath Q) (u : Fin Q.numVerts) (h : p.src = u) :
    qComp p ⟨u, u, .nil u⟩ h = p := by
  rcases p with ⟨s, t, path⟩
  dsimp at h
  subst h
  simp [qComp, qpath_comp_nil_right]

lemma qComp_nil_left {Q : FinQuiver} (w : Fin Q.numVerts) (q : QuiverPath Q) (h : w = q.tgt) :
    qComp ⟨w, w, .nil w⟩ q h = q := by
  rcases q with ⟨s, t, path⟩
  dsimp at h
  subst h
  simp [qComp, QPath.comp]

lemma quiverPath_ext {Q : FinQuiver} {p q : QuiverPath Q}
    (hs : p.src = q.src) (ht : p.tgt = q.tgt) (hp : HEq p.path q.path) : p = q := by
  rcases p with ⟨sp, tp, pp⟩
  rcases q with ⟨sq, tq, pq⟩
  dsimp at hs ht hp
  subst hs
  subst ht
  cases hp
  rfl

lemma mem_pathsOfLength_iff {Q : FinQuiver} :
    ∀ (l : Nat) (p : QuiverPath Q), p ∈ pathsOfLength Q l ↔ p.path.length = l := by
  intro l
  induction l with
  | zero =>
      intro p
      simp only [pathsOfLength, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨v, rfl⟩
        rfl
      · intro hp
        rcases p with ⟨u, v, path⟩
        cases path with
        | nil => exact ⟨u, rfl⟩
        | cons a q => simp [QPath.length] at hp
  | succ l ih =>
      intro p
      simp only [pathsOfLength, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨q, hq, a, ha⟩
        split_ifs at ha with h
        · injection ha with hqp
          subst hqp
          simp [QPath.length, qpath_cast_length, (ih q).mp hq]
      · intro hp
        rcases p with ⟨u, v, path⟩
        cases path with
        | nil => simp [QPath.length] at hp
        | cons a q =>
            simp only [QPath.length, Nat.add_right_cancel_iff] at hp
            refine ⟨⟨u, Q.src a, q⟩, (ih _).mpr hp, a, ?_⟩
            simp

lemma mem_pathsLt_iff {Q : FinQuiver} {m : Nat} {p : QuiverPath Q} :
    p ∈ pathsLt Q m ↔ p.path.length < m := by
  simp only [pathsLt, List.mem_flatMap, List.mem_range, mem_pathsOfLength_iff]
  exact ⟨fun ⟨l, hl, hpl⟩ => hpl ▸ hl, fun hp => ⟨p.path.length, hp, rfl⟩⟩

lemma nodup_pathsOfLength (Q : FinQuiver) :
    ∀ l : Nat, (pathsOfLength Q l).Nodup := by
  intro l
  induction l with
  | zero =>
      apply List.Nodup.map
      · intro v w h
        exact congrArg QuiverPath.src h
      · exact List.nodup_finRange Q.numVerts
  | succ l ih =>
      rw [pathsOfLength, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro q _
        apply List.Nodup.filterMap _ (List.nodup_finRange Q.numArrows)
        intro a a' b ha ha'
        by_cases h : Q.src a = q.tgt
        · by_cases h' : Q.src a' = q.tgt
          · simp [h] at ha
            simp [h'] at ha'
            have h1 : quiverPathHeadArrow? b = some a := by rw [← ha]; rfl
            have h2 : quiverPathHeadArrow? b = some a' := by rw [← ha']; rfl
            exact Option.some.inj (h1.symm.trans h2)
          · simp [h'] at ha'
        · simp [h] at ha
      · rw [List.pairwise_iff_get]
        intro i j hij b hb₁ hb₂
        simp only [List.mem_filterMap, List.mem_finRange, true_and] at hb₁ hb₂
        rcases hb₁ with ⟨a₁, ha₁⟩
        rcases hb₂ with ⟨a₂, ha₂⟩
        have h₁ : Q.src a₁ = ((pathsOfLength Q l).get i).tgt := by
          by_contra hne
          rw [dif_neg hne] at ha₁
          cases ha₁
        have h₂ : Q.src a₂ = ((pathsOfLength Q l).get j).tgt := by
          by_contra hne
          rw [dif_neg hne] at ha₂
          cases ha₂
        rw [dif_pos h₁] at ha₁
        rw [dif_pos h₂] at ha₂
        injection ha₁ with hb₁'
        injection ha₂ with hb₂'
        have ht1 : quiverPathTail? b = some ((pathsOfLength Q l).get i) := by
          rw [← hb₁']
          exact quiverPathTail?_cons _ a₁ h₁
        have ht2 : quiverPathTail? b = some ((pathsOfLength Q l).get j) := by
          rw [← hb₂']
          exact quiverPathTail?_cons _ a₂ h₂
        have heq := Option.some.inj (ht1.symm.trans ht2)
        exact hij.ne (ih.get_inj_iff.mp heq)

lemma nodup_pathsLt (Q : FinQuiver) (m : Nat) : (pathsLt Q m).Nodup := by
  rw [pathsLt, List.nodup_flatMap]
  refine ⟨fun l _ => nodup_pathsOfLength Q l, ?_⟩
  rw [List.pairwise_iff_get]
  intro i j hij
  intro p hp₁ hp₂
  rw [mem_pathsOfLength_iff] at hp₁ hp₂
  have hij' : (List.range m).get i ≠ (List.range m).get j :=
    (List.nodup_range).get_inj_iff.ne.mpr hij.ne
  exact hij' (hp₁.symm.trans hp₂)

end PathLemmas

section IdealAndEvalLemmas

lemma inIdealPow_mul_right {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (J : A → Prop) (h_mul_right : ∀ a b, J a → J (a * b))
    {l : Nat} {a : A} (ha : InIdealPow (k := k) J l a) (b : A) :
    InIdealPow (k := k) J l (a * b) := by
  induction ha with
  | zero m =>
      rw [zero_mul]
      exact .zero m
  | add _ _ iha ihb =>
      rw [add_mul]
      exact .add iha ihb
  | smul c _ iha =>
      rw [smul_mul_assoc]
      exact .smul c iha
  | base => exact .base
  | one h => exact .one (h_mul_right _ b h)
  | mul hx _ ihy =>
      rw [mul_assoc]
      exact .mul hx ihy

lemma inIdealPow_mul_left {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (J : A → Prop) (h_mul_left : ∀ a b, J b → J (a * b))
    {l : Nat} {b : A} (hb : InIdealPow (k := k) J l b) (a : A) :
    InIdealPow (k := k) J l (a * b) := by
  induction hb with
  | zero m =>
      rw [mul_zero]
      exact .zero m
  | add _ _ iha ihb =>
      rw [mul_add]
      exact .add iha ihb
  | smul c _ iha =>
      rw [mul_smul_comm]
      exact .smul c iha
  | base => exact .base
  | one h => exact .one (h_mul_left a _ h)
  | mul hx hy =>
      rw [← mul_assoc]
      exact .mul (h_mul_left a _ hx) hy

lemma inIdealPow_le {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (J : A → Prop) (h_mul_right : ∀ a b, J a → J (a * b))
    {n : Nat} {a : A} (ha : InIdealPow (k := k) J n a) :
    ∀ m : Nat, m ≤ n → InIdealPow (k := k) J m a := by
  induction ha with
  | zero _ => intro m _; exact .zero m
  | add _ _ iha ihb => intro m hm; exact .add (iha m hm) (ihb m hm)
  | smul c _ iha => intro m hm; exact .smul c (iha m hm)
  | base =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact .base
  | one h =>
      intro m hm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
      · exact .base
      · exact .one h
  | mul hx _ ihy =>
      intro m hm
      cases m with
      | zero => exact .base
      | succ m' => exact .mul hx (ihy m' (Nat.succ_le_succ_iff.mp hm))

lemma inIdealPow_one_mem {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (J : A → Prop) (h_zero : J 0) (h_add : ∀ a b, J a → J b → J (a + b))
    (h_smul : ∀ (c : k) a, J a → J (c • a)) (h_mul_right : ∀ a b, J a → J (a * b))
    {a : A} (ha : InIdealPow (k := k) J 1 a) : J a := by
  generalize hn : (1 : Nat) = n at ha
  induction ha with
  | zero _ => exact h_zero
  | add _ _ iha ihb => exact h_add _ _ (iha hn) (ihb hn)
  | smul c _ iha => exact h_smul c _ (iha hn)
  | base => cases hn
  | one h => exact h
  | mul hx _ _ => exact h_mul_right _ _ hx

lemma inIdealPow_mul {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (J : A → Prop) (h_mul_left : ∀ a b, J b → J (a * b))
    {l₁ l₂ : Nat} {a b : A}
    (ha : InIdealPow (k := k) J l₁ a) (hb : InIdealPow (k := k) J l₂ b) :
    InIdealPow (k := k) J (l₁ + l₂) (a * b) := by
  induction ha with
  | zero m =>
      rw [zero_mul]
      exact .zero (m + l₂)
  | add _ _ iha ihb =>
      rw [add_mul]
      exact .add iha ihb
  | smul c _ iha =>
      rw [smul_mul_assoc]
      exact .smul c iha
  | base =>
      simpa [Nat.zero_add] using inIdealPow_mul_left J h_mul_left hb _
  | one h =>
      rw [Nat.add_comm]
      exact .mul h hb
  | mul hx _ ihy =>
      rw [Nat.succ_add, mul_assoc]
      exact .mul hx ihy

lemma evalQPath_left_e {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {u v : Fin G.Q.numVerts} (p : QPath G.Q u v) :
    G.e v * evalQPath G.e G.x p = evalQPath G.e G.x p := by
  cases p with
  | nil =>
      simp only [evalQPath]
      exact G.e_idem u
  | cons a q =>
      simp only [evalQPath]
      rw [← mul_assoc, G.x_left a]

lemma evalQPath_right_e {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {u v : Fin G.Q.numVerts} (p : QPath G.Q u v) :
    evalQPath G.e G.x p * G.e u = evalQPath G.e G.x p := by
  induction p with
  | nil =>
      simp only [evalQPath]
      exact G.e_idem u
  | cons a q ih =>
      simp only [evalQPath]
      rw [mul_assoc, ih]

lemma evalQPath_comp {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {u v w : Fin G.Q.numVerts}
    (p : QPath G.Q v w) (q : QPath G.Q u v) :
    evalQPath G.e G.x (p.comp q) = evalQPath G.e G.x p * evalQPath G.e G.x q := by
  induction p with
  | nil =>
      simp only [QPath.comp, evalQPath]
      exact (evalQPath_left_e G q).symm
  | cons a p' ih =>
      simp only [QPath.comp, evalQPath]
      rw [ih, mul_assoc]

lemma evalPath_qComp {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (p q : QuiverPath G.Q) (h : p.src = q.tgt) :
    evalPath G.e G.x (qComp p q h) = evalPath G.e G.x p * evalPath G.e G.x q := by
  rcases p with ⟨sp, tp, pp⟩
  rcases q with ⟨sq, tq, pq⟩
  dsimp at h
  subst h
  exact evalQPath_comp G pp pq

lemma evalPath_mul_ne {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (p q : QuiverPath G.Q) (h : p.src ≠ q.tgt) :
    evalPath G.e G.x p * evalPath G.e G.x q = 0 := by
  have hp : evalPath G.e G.x p = evalPath G.e G.x p * G.e p.src :=
    (evalQPath_right_e G p.path).symm
  have hq : evalPath G.e G.x q = G.e q.tgt * evalPath G.e G.x q :=
    (evalQPath_left_e G q.path).symm
  calc
    evalPath G.e G.x p * evalPath G.e G.x q
        = (evalPath G.e G.x p * G.e p.src) * (G.e q.tgt * evalPath G.e G.x q) := by
          conv_lhs => rw [hp, hq]
    _ = evalPath G.e G.x p * (G.e p.src * G.e q.tgt) * evalPath G.e G.x q := by
          simp [mul_assoc]
    _ = 0 := by rw [G.e_orth _ _ h, mul_zero, zero_mul]

lemma evalQPath_mem_inIdealPow {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {u v : Fin G.Q.numVerts} (p : QPath G.Q u v) :
    InIdealPow (k := k) G.J p.length (evalQPath G.e G.x p) := by
  induction p with
  | nil => exact .base
  | cons a q ih =>
      simp only [evalQPath, QPath.length]
      exact .mul (G.x_mem_J a) ih

lemma evalPath_eq_zero_of_le {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {p : QuiverPath G.Q} (hp : G.m ≤ p.path.length) :
    evalPath G.e G.x p = 0 :=
  G.j_nilpotent _ (inIdealPow_le G.J G.j_mul_right (evalQPath_mem_inIdealPow G p.path) G.m hp)

end IdealAndEvalLemmas

section PathAlgebraOps

lemma evalPathAlg_zero {k A : Type*} [Field k] [Ring A] [Algebra k A] {Q : FinQuiver}
    (e : Fin Q.numVerts → A) (x : Fin Q.numArrows → A) :
    evalPathAlg (k := k) e x 0 = 0 := by
  simp [evalPathAlg]

lemma evalPathAlg_single {k A : Type*} [Field k] [Ring A] [Algebra k A] {Q : FinQuiver}
    (e : Fin Q.numVerts → A) (x : Fin Q.numArrows → A) (p : QuiverPath Q) (c : k) :
    evalPathAlg (k := k) e x (Finsupp.single p c) = c • evalPath e x p := by
  simp [evalPathAlg, Finsupp.sum_single_index]

lemma evalPathAlg_add {k A : Type*} [Field k] [Ring A] [Algebra k A] {Q : FinQuiver}
    (e : Fin Q.numVerts → A) (x : Fin Q.numArrows → A) (f g : PathAlgebra k Q) :
    evalPathAlg (k := k) e x (f + g) = evalPathAlg e x f + evalPathAlg e x g := by
  simp only [evalPathAlg]
  exact Finsupp.sum_add_index' (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _)

lemma evalPathAlg_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {Q : FinQuiver}
    (e : Fin Q.numVerts → A) (x : Fin Q.numArrows → A) (c : k) (f : PathAlgebra k Q) :
    evalPathAlg (k := k) e x (c • f) = c • evalPathAlg e x f := by
  induction f using Finsupp.induction with
  | zero => simp [evalPathAlg_zero]
  | single_add p d f' _ _ ih =>
      rw [smul_add, evalPathAlg_add, evalPathAlg_add, smul_add, ih]
      simp [Finsupp.smul_single, evalPathAlg_single, smul_smul]

lemma evalPathAlg_list_sum {k A : Type*} [Field k] [Ring A] [Algebra k A] {Q : FinQuiver}
    (e : Fin Q.numVerts → A) (x : Fin Q.numArrows → A) (L : List (PathAlgebra k Q)) :
    evalPathAlg (k := k) e x L.sum = (L.map (evalPathAlg e x)).sum := by
  induction L with
  | nil => simp [evalPathAlg_zero]
  | cons a t ih => simp [evalPathAlg_add, ih]

lemma evalPathAlg_fin_sum {k A : Type*} [Field k] [Ring A] [Algebra k A] {Q : FinQuiver}
    (e : Fin Q.numVerts → A) (x : Fin Q.numArrows → A) {n : Nat} (f : Fin n → PathAlgebra k Q) :
    evalPathAlg (k := k) e x (∑ i, f i) = ∑ i, evalPathAlg e x (f i) := by
  rw [Fin.sum_univ_def, Fin.sum_univ_def, evalPathAlg_list_sum, List.map_map]
  rfl

lemma evalPathAlg_pathOne {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) :
    evalPathAlg (k := k) G.e G.x (pathOne k G.Q) = 1 := by
  rw [pathOne, evalPathAlg_list_sum, List.map_map]
  have h : (List.map (evalPathAlg G.e G.x ∘ fun v => Finsupp.single ⟨v, v, .nil v⟩ (1 : k))
      (List.finRange G.Q.numVerts)) = (List.finRange G.Q.numVerts).map G.e := by
    apply List.map_congr_left
    intro v _
    simp [evalPathAlg_single, evalPath, evalQPath]
  rw [h, G.e_sum]

lemma pathMul_zero_left {k : Type*} [Field k] {Q : FinQuiver} (g : PathAlgebra k Q) :
    pathMul 0 g = 0 := by
  simp [pathMul]

lemma pathMul_zero_right {k : Type*} [Field k] {Q : FinQuiver} (f : PathAlgebra k Q) :
    pathMul f 0 = 0 := by
  simp [pathMul]

lemma pathMul_add_left {k : Type*} [Field k] {Q : FinQuiver} (f₁ f₂ g : PathAlgebra k Q) :
    pathMul (f₁ + f₂) g = pathMul f₁ g + pathMul f₂ g := by
  simp only [pathMul]
  apply Finsupp.sum_add_index'
  · intro _
    simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    congr 1
    ext q d
    split_ifs <;> simp [add_mul, Finsupp.single_add]

lemma pathMul_add_right {k : Type*} [Field k] {Q : FinQuiver} (f g₁ g₂ : PathAlgebra k Q) :
    pathMul f (g₁ + g₂) = pathMul f g₁ + pathMul f g₂ := by
  simp only [pathMul]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p c => ?_
  apply Finsupp.sum_add_index'
  · intro _
    split_ifs <;> simp
  · intro q d₁ d₂
    split_ifs <;> simp [mul_add, Finsupp.single_add]

lemma pathMul_smul_left {k : Type*} [Field k] {Q : FinQuiver}
    (c : k) (f g : PathAlgebra k Q) :
    pathMul (c • f) g = c • pathMul f g := by
  induction f using Finsupp.induction with
  | zero => simp [pathMul_zero_left]
  | single_add p d f' _ _ ih =>
      rw [smul_add, pathMul_add_left, pathMul_add_left, smul_add, ih]
      congr 1
      unfold pathMul
      rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Finsupp.smul_sum]
      refine Finsupp.sum_congr fun q e => ?_
      split_ifs <;> simp [smul_eq_mul, mul_assoc]

lemma pathMul_smul_right {k : Type*} [Field k] {Q : FinQuiver}
    (c : k) (f g : PathAlgebra k Q) :
    pathMul f (c • g) = c • pathMul f g := by
  induction g using Finsupp.induction with
  | zero => simp [pathMul_zero_right]
  | single_add q d g' _ _ ih =>
      rw [smul_add, pathMul_add_right, pathMul_add_right, smul_add, ih]
      congr 1
      unfold pathMul
      rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr fun p e => ?_
      rw [Finsupp.smul_single, Finsupp.sum_single_index (by split_ifs <;> simp),
        Finsupp.sum_single_index (by split_ifs <;> simp)]
      split_ifs <;> simp [smul_eq_mul, mul_left_comm]

lemma pathMul_single_single {k : Type*} [Field k] {Q : FinQuiver}
    (p q : QuiverPath Q) (c d : k) :
    pathMul (Finsupp.single p c) (Finsupp.single q d) =
      if h : p.src = q.tgt then Finsupp.single (qComp p q h) (c * d) else 0 := by
  unfold pathMul
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
  rfl

lemma evalPathAlg_pathMul {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (f g : PathAlgebra k G.Q) :
    evalPathAlg G.e G.x (pathMul f g) =
      evalPathAlg G.e G.x f * evalPathAlg G.e G.x g := by
  induction f using Finsupp.induction with
  | zero => simp [pathMul_zero_left, evalPathAlg_zero]
  | single_add p c f' _ _ ihf =>
      rw [pathMul_add_left, evalPathAlg_add, evalPathAlg_add, add_mul, ihf]
      congr 1
      clear ihf
      induction g using Finsupp.induction with
      | zero => simp [pathMul_zero_right, evalPathAlg_zero]
      | single_add q d g' _ _ ihg =>
          rw [pathMul_add_right, evalPathAlg_add, evalPathAlg_add, mul_add, ihg]
          congr 1
          rw [pathMul_single_single, evalPathAlg_single, evalPathAlg_single]
          split_ifs with h
          · rw [evalPathAlg_single, evalPath_qComp G p q h]
            rw [smul_mul_smul_comm]
          · rw [evalPathAlg_zero, smul_mul_smul_comm, evalPath_mul_ne G p q h, smul_zero]

lemma pathMul_length_eq {k : Type*} [Field k] {Q : FinQuiver} {l₁ l₂ : Nat}
    {f₁ f₂ : PathAlgebra k Q}
    (hf₁ : ∀ p, f₁ p ≠ 0 → p.path.length = l₁)
    (hf₂ : ∀ q, f₂ q ≠ 0 → q.path.length = l₂) :
    ∀ r, pathMul f₁ f₂ r ≠ 0 → r.path.length = l₁ + l₂ := by
  induction f₁ using Finsupp.induction with
  | zero => simp [pathMul_zero_left]
  | single_add p₁ c₁ f₁' hp₁ hc₁ ih₁ =>
      have hp₁_len : p₁.path.length = l₁ := by
        apply hf₁ p₁
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hp₁, add_zero]
        exact hc₁
      have hf₁' : ∀ q, f₁' q ≠ 0 → q.path.length = l₁ := by
        intro q hq
        apply hf₁ q
        have hne : q ≠ p₁ := fun h => hp₁ (h ▸ Finsupp.mem_support_iff.mpr hq)
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
        exact hq
      intro r hr
      rw [pathMul_add_left, Finsupp.add_apply] at hr
      by_cases h1r : pathMul (Finsupp.single p₁ c₁) f₂ r ≠ 0
      · clear hr ih₁ hf₁' hf₁ hp₁ hc₁ f₁'
        induction f₂ using Finsupp.induction with
        | zero => simp [pathMul_zero_right] at h1r
        | single_add p₂ c₂ f₂' hp₂ hc₂ ih₂ =>
            have hp₂_len : p₂.path.length = l₂ := by
              apply hf₂ p₂
              rw [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.notMem_support_iff.mp hp₂, add_zero]
              exact hc₂
            have hf₂' : ∀ q, f₂' q ≠ 0 → q.path.length = l₂ := by
              intro q hq
              apply hf₂ q
              have hne : q ≠ p₂ := fun h => hp₂ (h ▸ Finsupp.mem_support_iff.mpr hq)
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
              exact hq
            rw [pathMul_add_right, Finsupp.add_apply] at h1r
            by_cases h12 : pathMul (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) r ≠ 0
            · rw [pathMul_single_single] at h12
              split_ifs at h12 with hcomp
              · by_cases hreq : r = qComp p₁ p₂ hcomp
                · subst hreq
                  rw [qComp_length, hp₁_len, hp₂_len]
                · exact absurd (Finsupp.single_eq_of_ne hreq) h12
              · exact absurd rfl h12
            · apply ih₂ hf₂'
              intro h0
              apply h1r
              rw [not_not.mp h12, h0, add_zero]
      · apply ih₁ hf₁'
        intro h0
        apply hr
        rw [not_not.mp h1r, h0, zero_add]

lemma pierceBlock_zero {k : Type*} [Field k] {Q : FinQuiver}
    (u w : Fin Q.numVerts) : pierceBlock (k := k) u w 0 = 0 := by
  simp [pierceBlock, pathMul_zero_left, pathMul_zero_right]

lemma pierceBlock_add {k : Type*} [Field k] {Q : FinQuiver}
    (u w : Fin Q.numVerts) (f g : PathAlgebra k Q) :
    pierceBlock u w (f + g) = pierceBlock u w f + pierceBlock u w g := by
  simp [pierceBlock, pathMul_add_left, pathMul_add_right]

lemma pierceBlock_smul {k : Type*} [Field k] {Q : FinQuiver}
    (u w : Fin Q.numVerts) (c : k) (f : PathAlgebra k Q) :
    pierceBlock u w (c • f) = c • pierceBlock u w f := by
  simp [pierceBlock, pathMul_smul_left, pathMul_smul_right]

lemma pierceBlock_single {k : Type*} [Field k] {Q : FinQuiver}
    (u w : Fin Q.numVerts) (p : QuiverPath Q) (c : k) :
    pierceBlock u w (Finsupp.single p c) =
      if p.src = u ∧ p.tgt = w then Finsupp.single p c else 0 := by
  unfold pierceBlock
  rw [pathMul_single_single]
  by_cases h1 : p.src = u
  · rw [dif_pos h1, qComp_nil_right p u h1, mul_one, pathMul_single_single]
    by_cases h2 : w = p.tgt
    · rw [dif_pos h2, qComp_nil_left w p h2, one_mul, if_pos ⟨h1, h2.symm⟩]
    · rw [dif_neg h2, if_neg (fun h => h2 h.2.symm)]
  · rw [dif_neg h1, pathMul_zero_right, if_neg (fun h => h1 h.1)]

lemma pierceBlock_apply {k : Type*} [Field k] {Q : FinQuiver}
    (u w : Fin Q.numVerts) (f : PathAlgebra k Q) (p : QuiverPath Q) :
    pierceBlock u w f p = if p.src = u ∧ p.tgt = w then f p else 0 := by
  induction f using Finsupp.induction with
  | zero => simp [pierceBlock_zero]
  | single_add q c f' _ _ ih =>
      rw [pierceBlock_add, pierceBlock_single, Finsupp.add_apply, ih]
      by_cases hq : q.src = u ∧ q.tgt = w
      · rw [if_pos hq]
        by_cases hpq : q = p
        · subst hpq
          rw [Finsupp.add_apply]
          simp [hq]
        · have hpq' : p ≠ q := fun h => hpq h.symm
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hpq', zero_add]
          split_ifs <;> simp
      · rw [if_neg hq, Finsupp.zero_apply, zero_add]
        by_cases hpq : q = p
        · subst hpq
          rw [if_neg hq, Finsupp.add_apply, Finsupp.single_eq_same]
          simp [hq]
        · have hpq' : p ≠ q := fun h => hpq h.symm
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hpq', zero_add]

lemma evalPathAlg_pierceBlock {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (u w : Fin G.Q.numVerts) (f : PathAlgebra k G.Q) :
    evalPathAlg G.e G.x (pierceBlock u w f) = G.e w * evalPathAlg G.e G.x f * G.e u := by
  unfold pierceBlock
  rw [evalPathAlg_pathMul, evalPathAlg_pathMul]
  simp [evalPathAlg_single, evalPath, evalQPath, mul_assoc]

end PathAlgebraOps

section SurjectivityAndAdmissibility

lemma inIdealPow_evalPathAlg {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {l : Nat} {f : PathAlgebra k G.Q}
    (hf : InArrowIdealPow l f) :
    InIdealPow (k := k) G.J l (evalPathAlg G.e G.x f) := by
  classical
  unfold evalPathAlg
  rw [Finsupp.sum]
  refine Finset.sum_induction _ (InIdealPow (k := k) G.J l) (fun _ _ ha hb => .add ha hb) (.zero l) ?_
  intro p hp
  apply InIdealPow.smul
  exact inIdealPow_le G.J G.j_mul_right (evalQPath_mem_inIdealPow G p.path) l
    (hf p (Finsupp.mem_support_iff.mp hp))

lemma sum_single_fin_support {k : Type*} [Field k] {Q : FinQuiver} {n : Nat}
    (g : Fin n → QuiverPath Q) (c : Fin n → k) {p : QuiverPath Q}
    (hp : (∑ e : Fin n, Finsupp.single (g e) (c e)) p ≠ 0) :
    ∃ e : Fin n, p = g e := by
  by_contra hnone
  push_neg at hnone
  apply hp
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  exact Finsupp.single_eq_of_ne (hnone e)

lemma exists_exact_length_approx {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) :
    ∀ l : Nat, 1 ≤ l → ∀ a : A, InIdealPow (k := k) G.J l a →
      ∃ f : PathAlgebra k G.Q,
        (∀ p, f p ≠ 0 → p.path.length = l) ∧
        InIdealPow (k := k) G.J (l + 1) (a - evalPathAlg G.e G.x f) := by
  have h1 : ∀ a : A, G.J a →
      ∃ f : PathAlgebra k G.Q,
        (∀ p, f p ≠ 0 → p.path.length = 1) ∧
        InIdealPow (k := k) G.J 2 (a - evalPathAlg G.e G.x f) := by
    intro a ha
    rcases G.x_span a ha with ⟨c, j2, hj2, hsum⟩
    refine ⟨∑ e : Fin G.Q.numArrows,
      Finsupp.single ⟨G.Q.src e, G.Q.tgt e, .cons e (.nil (G.Q.src e))⟩ (c e), ?_, ?_⟩
    · intro p hp
      rcases sum_single_fin_support _ c hp with ⟨e, rfl⟩
      rfl
    · have heval : evalPathAlg G.e G.x (∑ e : Fin G.Q.numArrows,
          Finsupp.single ⟨G.Q.src e, G.Q.tgt e, .cons e (.nil (G.Q.src e))⟩ (c e)) =
          ((List.finRange G.Q.numArrows).map fun e => c e • G.x e).sum := by
        rw [evalPathAlg_fin_sum, Fin.sum_univ_def]
        congr 1
        apply List.map_congr_left
        intro e _
        simp [evalPathAlg_single, evalPath, evalQPath, G.x_right]
      rw [heval]
      have hdiff : a - ((List.finRange G.Q.numArrows).map fun e => c e • G.x e).sum = j2 := by
        rw [hsum]
        abel
      rw [hdiff]
      exact hj2
  intro l
  induction l with
  | zero => intro hl; omega
  | succ l' ih =>
      intro _ a ha
      cases l' with
      | zero =>
          exact h1 a (inIdealPow_one_mem G.J G.j_zero G.j_add G.j_smul G.j_mul_right ha)
      | succ l'' =>
          have hl'' : 1 ≤ l'' + 1 := Nat.succ_le_succ (Nat.zero_le _)
          generalize hm : l'' + 2 = m at ha
          induction ha with
          | zero _ =>
              refine ⟨0, fun p hp => absurd rfl hp, ?_⟩
              rw [evalPathAlg_zero, sub_zero]
              exact .zero _
          | add _ _ iha ihb =>
              rcases iha hm with ⟨f₁, hf₁, hr₁⟩
              rcases ihb hm with ⟨f₂, hf₂, hr₂⟩
              refine ⟨f₁ + f₂, ?_, ?_⟩
              · intro p hp
                by_cases h1p : f₁ p ≠ 0
                · exact hf₁ p h1p
                · by_cases h2p : f₂ p ≠ 0
                  · exact hf₂ p h2p
                  · exfalso
                    apply hp
                    rw [Finsupp.add_apply, not_not.mp h1p, not_not.mp h2p, add_zero]
              · rw [evalPathAlg_add, add_sub_add_comm]
                exact .add hr₁ hr₂
          | smul c _ iha =>
              rcases iha hm with ⟨f, hf, hr⟩
              refine ⟨c • f, ?_, ?_⟩
              · intro p hp
                apply hf p
                intro hfp
                apply hp
                rw [Finsupp.smul_apply, hfp, smul_zero]
              · rw [evalPathAlg_smul, ← smul_sub]
                exact .smul c hr
          | base => cases hm
          | one _ => cases hm
          | @mul k0 x y hx hy _ =>
              have hml : k0 = l'' + 1 := (Nat.succ.inj hm).symm
              subst hml
              rcases h1 x hx with ⟨f₁, hf₁, hr₁⟩
              rcases ih hl'' y hy with ⟨f₂, hf₂, hr₂⟩
              refine ⟨pathMul f₁ f₂, ?_, ?_⟩
              · have hlen := pathMul_length_eq hf₁ hf₂
                simpa [Nat.add_comm] using hlen
              · rw [evalPathAlg_pathMul]
                have hdecomp : x * y - evalPathAlg G.e G.x f₁ * evalPathAlg G.e G.x f₂ =
                    (x - evalPathAlg G.e G.x f₁) * evalPathAlg G.e G.x f₂ +
                    evalPathAlg G.e G.x f₁ * (y - evalPathAlg G.e G.x f₂) +
                    (x - evalPathAlg G.e G.x f₁) * (y - evalPathAlg G.e G.x f₂) := by
                  simp only [sub_mul, mul_sub]
                  abel
                rw [hdecomp]
                have hf₁_pow : InIdealPow (k := k) G.J 1 (evalPathAlg G.e G.x f₁) :=
                  inIdealPow_evalPathAlg G (fun p hp => (hf₁ p hp).ge)
                have hf₂_pow : InIdealPow (k := k) G.J (l'' + 1) (evalPathAlg G.e G.x f₂) :=
                  inIdealPow_evalPathAlg G (fun p hp => (hf₂ p hp).ge)
                apply InIdealPow.add
                · apply InIdealPow.add
                  · exact inIdealPow_le G.J G.j_mul_right
                      (inIdealPow_mul G.J G.j_mul_left hr₁ hf₂_pow) _ (by omega)
                  · exact inIdealPow_le G.J G.j_mul_right
                      (inIdealPow_mul G.J G.j_mul_left hf₁_pow hr₂) _ (by omega)
                · exact inIdealPow_le G.J G.j_mul_right
                    (inIdealPow_mul G.J G.j_mul_left hr₁ hr₂) _ (by omega)

lemma exists_inTruncated_of_inIdealPow {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) :
    ∀ n : Nat, ∀ l : Nat, 1 ≤ l → l + n = G.m → ∀ a : A, InIdealPow (k := k) G.J l a →
      ∃ f : PathAlgebra k G.Q, InTruncated G.m f ∧ evalPathAlg G.e G.x f = a := by
  intro n
  induction n with
  | zero =>
      intro l _ hlm a ha
      rw [Nat.add_zero] at hlm
      subst hlm
      refine ⟨0, fun p hp => absurd rfl hp, ?_⟩
      rw [evalPathAlg_zero, G.j_nilpotent a ha]
  | succ n ih =>
      intro l hl hlm a ha
      rcases exists_exact_length_approx G l hl a ha with ⟨f₁, hf₁, hr⟩
      rcases ih (l + 1) (by omega) (by omega) _ hr with ⟨f₂, hf₂, heval₂⟩
      refine ⟨f₁ + f₂, ?_, ?_⟩
      · intro p hp
        by_cases h1p : f₁ p ≠ 0
        · rw [hf₁ p h1p]
          omega
        · by_cases h2p : f₂ p ≠ 0
          · exact hf₂ p h2p
          · exfalso
            apply hp
            rw [Finsupp.add_apply, not_not.mp h1p, not_not.mp h2p, add_zero]
      · rw [evalPathAlg_add, heval₂, add_sub_cancel]

lemma exists_inTruncated_evalPathAlg_eq {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (a : A) :
    ∃ f : PathAlgebra k G.Q, InTruncated G.m f ∧ evalPathAlg G.e G.x f = a := by
  rcases G.basic_span a with ⟨c, j, hj, ha⟩
  let f₀ : PathAlgebra k G.Q :=
    ∑ v : Fin G.Q.numVerts, Finsupp.single ⟨v, v, .nil v⟩ (c v)
  have hf₀_trunc : InTruncated G.m f₀ := by
    intro p hp
    rcases sum_single_fin_support _ c hp with ⟨v, rfl⟩
    have hm := G.m_ge_two
    dsimp [QPath.length]
    omega
  have hf₀_eval : evalPathAlg G.e G.x f₀ = ((List.finRange G.Q.numVerts).map fun v => c v • G.e v).sum := by
    rw [evalPathAlg_fin_sum, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro v _
    simp [evalPathAlg_single, evalPath, evalQPath]
  have hj1 : InIdealPow (k := k) G.J 1 j := .one hj
  have hm1 : 1 ≤ G.m := by have := G.m_ge_two; omega
  rcases exists_inTruncated_of_inIdealPow G (G.m - 1) 1 (le_refl 1) (by omega) j hj1 with
    ⟨fj, hfj_trunc, hfj_eval⟩
  refine ⟨f₀ + fj, ?_, ?_⟩
  · intro p hp
    by_cases h0p : f₀ p ≠ 0
    · exact hf₀_trunc p h0p
    · by_cases hjp : fj p ≠ 0
      · exact hfj_trunc p hjp
      · exfalso
        apply hp
        rw [Finsupp.add_apply, not_not.mp h0p, not_not.mp hjp, add_zero]
  · rw [evalPathAlg_add, hf₀_eval, hfj_eval, ← ha]

lemma inArrowIdealPow_two_of_ker {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {f : PathAlgebra k G.Q}
    (hf : evalPathAlg G.e G.x f = 0) : InArrowIdealPow 2 f := by
  let f₀ : PathAlgebra k G.Q := f.filter (fun p => p.path.length = 0)
  let f₁ : PathAlgebra k G.Q := f.filter (fun p => p.path.length = 1)
  let f₂ : PathAlgebra k G.Q := f.filter (fun p => 2 ≤ p.path.length)
  have hsplit : f = f₀ + f₁ + f₂ := by
    ext p
    simp only [f₀, f₁, f₂, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases h0 : p.path.length = 0
    · simp [h0]
    · by_cases h1 : p.path.length = 1
      · simp [h0, h1]
      · have h2 : 2 ≤ p.path.length := by omega
        simp [h0, h1, h2]
  have hf₀_form : f₀ = ∑ v : Fin G.Q.numVerts, Finsupp.single ⟨v, v, .nil v⟩ (f ⟨v, v, .nil v⟩) := by
    ext p
    rw [Finsupp.finset_sum_apply]
    simp only [f₀, Finsupp.filter_apply]
    split_ifs with hlen
    · rcases p with ⟨u, v, path⟩
      obtain ⟨rfl, hpath⟩ := qpath_eq_nil path hlen
      cases hpath
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu
        rw [Finsupp.single_eq_of_ne]
        intro heq
        exact hbu (congrArg QuiverPath.src heq).symm
      · intro hmem
        exact absurd (Finset.mem_univ u) hmem
    · rw [Finset.sum_eq_zero]
      intro v _
      rw [Finsupp.single_eq_of_ne]
      intro heq
      subst heq
      exact hlen rfl
  have hf₁_form : f₁ = ∑ a : Fin G.Q.numArrows,
      Finsupp.single ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩
        (f ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩) := by
    ext p
    rw [Finsupp.finset_sum_apply]
    simp only [f₁, Finsupp.filter_apply]
    split_ifs with hlen
    · rcases p with ⟨u, v, path⟩
      obtain ⟨a, rfl, rfl, hpath⟩ := qpath_eq_cons_nil path hlen
      cases hpath
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        rw [Finsupp.single_eq_of_ne]
        intro heq
        exact hba (Option.some.inj (congrArg quiverPathHeadArrow? heq)).symm
      · intro hmem
        exact absurd (Finset.mem_univ a) hmem
    · rw [Finset.sum_eq_zero]
      intro a _
      rw [Finsupp.single_eq_of_ne]
      intro heq
      subst heq
      exact hlen rfl
  have heval_sum : evalPathAlg G.e G.x f₀ + evalPathAlg G.e G.x f₁ + evalPathAlg G.e G.x f₂ = 0 := by
    rw [← evalPathAlg_add, ← evalPathAlg_add, ← hsplit, hf]
  have heval₀ : evalPathAlg G.e G.x f₀ =
      ((List.finRange G.Q.numVerts).map fun v => f ⟨v, v, .nil v⟩ • G.e v).sum := by
    rw [hf₀_form, evalPathAlg_fin_sum, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro v _
    simp [evalPathAlg_single, evalPath, evalQPath]
  have heval₁ : evalPathAlg G.e G.x f₁ =
      ((List.finRange G.Q.numArrows).map fun a =>
        f ⟨G.Q.src a, G.Q.tgt a, .cons a (.nil (G.Q.src a))⟩ • G.x a).sum := by
    rw [hf₁_form, evalPathAlg_fin_sum, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [evalPathAlg_single, evalPath, evalQPath, G.x_right]
  have hf₂_pow : InIdealPow (k := k) G.J 2 (evalPathAlg G.e G.x f₂) := by
    apply inIdealPow_evalPathAlg G
    intro p hp
    simp only [f₂, Finsupp.filter_apply] at hp
    split_ifs at hp with hlen
    · exact hlen
    · exact absurd rfl hp
  have hf₁_J : G.J (evalPathAlg G.e G.x f₁) := by
    have hpow1 : InIdealPow (k := k) G.J 1 (evalPathAlg G.e G.x f₁) := by
      apply inIdealPow_evalPathAlg G
      intro p hp
      simp only [f₁, Finsupp.filter_apply] at hp
      split_ifs at hp with hlen
      · omega
      · exact absurd rfl hp
    exact inIdealPow_one_mem G.J G.j_zero G.j_add G.j_smul G.j_mul_right hpow1
  have hf₂_J : G.J (evalPathAlg G.e G.x f₂) :=
    inIdealPow_one_mem G.J G.j_zero G.j_add G.j_smul G.j_mul_right
      (inIdealPow_le G.J G.j_mul_right hf₂_pow 1 (by omega))
  have hf₀_eq : evalPathAlg G.e G.x f₀ = (-1 : k) • (evalPathAlg G.e G.x f₁ + evalPathAlg G.e G.x f₂) := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact heval_sum)
  have hf₀_J : G.J (evalPathAlg G.e G.x f₀) := by
    rw [hf₀_eq]
    exact G.j_smul (-1) _ (G.j_add _ _ hf₁_J hf₂_J)
  rw [heval₀] at hf₀_J
  have hc₀ := G.basic_indep _ hf₀_J
  have hf₀_zero : f₀ = 0 := by
    rw [hf₀_form]
    apply Finset.sum_eq_zero
    intro v _
    rw [hc₀ v, Finsupp.single_zero]
  have hf₀_eval_zero : evalPathAlg G.e G.x f₀ = 0 := by rw [hf₀_zero, evalPathAlg_zero]
  rw [hf₀_eval_zero, zero_add] at heval_sum
  have hf₁_eq : evalPathAlg G.e G.x f₁ = (-1 : k) • evalPathAlg G.e G.x f₂ := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left heval_sum
  have hf₁_pow2 : InIdealPow (k := k) G.J 2 (evalPathAlg G.e G.x f₁) := by
    rw [hf₁_eq]
    exact .smul (-1) hf₂_pow
  rw [heval₁] at hf₁_pow2
  have hc₁ := G.x_indep _ hf₁_pow2
  have hf₁_zero : f₁ = 0 := by
    rw [hf₁_form]
    apply Finset.sum_eq_zero
    intro a _
    rw [hc₁ a, Finsupp.single_zero]
  intro p hp
  have hfp2 : f p = f₂ p := by
    have := congrFun (congrArg DFunLike.coe hsplit) p
    rw [hf₀_zero, hf₁_zero, zero_add, zero_add] at this
    exact this
  rw [hfp2] at hp
  simp only [f₂, Finsupp.filter_apply] at hp
  split_ifs at hp with hlen
  · exact hlen
  · exact absurd rfl hp

lemma ker_of_inArrowIdealPow_m {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {f : PathAlgebra k G.Q}
    (hf : InArrowIdealPow G.m f) : evalPathAlg G.e G.x f = 0 :=
  G.j_nilpotent _ (inIdealPow_evalPathAlg G hf)

end SurjectivityAndAdmissibility

section TruncationAndComb

noncomputable def truncPart {k : Type*} [Field k] {Q : FinQuiver}
    (m : Nat) (f : PathAlgebra k Q) : PathAlgebra k Q :=
  f.filter (fun p => p.path.length < m)

noncomputable def tailPart {k : Type*} [Field k] {Q : FinQuiver}
    (m : Nat) (f : PathAlgebra k Q) : PathAlgebra k Q :=
  f.filter (fun p => m ≤ p.path.length)

lemma truncPart_add_tailPart {k : Type*} [Field k] {Q : FinQuiver}
    (m : Nat) (f : PathAlgebra k Q) : truncPart m f + tailPart m f = f := by
  ext p
  simp only [truncPart, tailPart, Finsupp.add_apply, Finsupp.filter_apply]
  by_cases h : p.path.length < m
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

lemma inTruncated_truncPart {k : Type*} [Field k] {Q : FinQuiver}
    (m : Nat) (f : PathAlgebra k Q) : InTruncated m (truncPart m f) := by
  intro p hp
  simp only [truncPart, Finsupp.filter_apply] at hp
  split_ifs at hp with h
  · exact h
  · exact absurd rfl hp

lemma inArrowIdealPow_tailPart {k : Type*} [Field k] {Q : FinQuiver}
    (m : Nat) (f : PathAlgebra k Q) : InArrowIdealPow m (tailPart m f) := by
  intro p hp
  simp only [tailPart, Finsupp.filter_apply] at hp
  split_ifs at hp with h
  · exact h
  · exact absurd rfl hp

lemma trunc_tail_unique {k : Type*} [Field k] {Q : FinQuiver}
    {m : Nat} {f g₁ g₂ : PathAlgebra k Q}
    (hg₁ : InTruncated m g₁) (hg₂ : InArrowIdealPow m g₂) (hfg : f = g₁ + g₂) :
    g₁ = truncPart m f ∧ g₂ = tailPart m f := by
  constructor
  · ext p
    have hfp := congrFun (congrArg DFunLike.coe hfg) p
    simp only [truncPart, Finsupp.filter_apply, Finsupp.add_apply] at hfp ⊢
    split_ifs with hp
    · by_cases hg2p : g₂ p = 0
      · rw [hfp, hg2p, add_zero]
      · exact absurd (hg₂ p hg2p) (by omega)
    · by_contra hg1p
      exact hp (hg₁ p hg1p)
  · ext p
    have hfp := congrFun (congrArg DFunLike.coe hfg) p
    simp only [tailPart, Finsupp.filter_apply, Finsupp.add_apply] at hfp ⊢
    split_ifs with hp
    · by_cases hg1p : g₁ p = 0
      · rw [hfp, hg1p, zero_add]
      · exact absurd (hg₁ p hg1p) (by omega)
    · by_contra hg2p
      exact hp (hg₂ p hg2p)

lemma finsupp_list_sum_apply {k : Type*} [Field k] {Q : FinQuiver}
    (L : List (PathAlgebra k Q)) (p : QuiverPath Q) :
    L.sum p = (L.map fun f => f p).sum := by
  induction L with
  | nil => simp
  | cons f t ih => simp [ih]

lemma combPaths_get {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (c : Fin (pathsLt Q m).length → k) (j : Fin (pathsLt Q m).length) :
    combPaths Q m c ((pathsLt Q m).get j) = c j := by
  unfold combPaths
  rw [finsupp_list_sum_apply, List.map_map, ← Fin.sum_univ_def]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    dsimp [Function.comp]
    rw [Finsupp.single_eq_of_ne]
    intro heq
    exact hij ((nodup_pathsLt Q m).get_inj_iff.mp heq).symm
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

lemma combPaths_not_mem {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (c : Fin (pathsLt Q m).length → k) {p : QuiverPath Q} (hp : p ∉ pathsLt Q m) :
    combPaths Q m c p = 0 := by
  unfold combPaths
  rw [finsupp_list_sum_apply, List.map_map, ← Fin.sum_univ_def]
  apply Finset.sum_eq_zero
  intro j _
  dsimp [Function.comp]
  rw [Finsupp.single_eq_of_ne]
  intro heq
  exact hp (heq ▸ List.get_mem _ _)

lemma inTruncated_combPaths {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (c : Fin (pathsLt Q m).length → k) :
    InTruncated m (combPaths Q m c) := by
  intro p hp
  by_contra hnot
  have hmem : p ∉ pathsLt Q m := by
    rw [mem_pathsLt_iff]
    exact hnot
  exact hp (combPaths_not_mem Q m c hmem)

lemma combPaths_inj {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    {c₁ c₂ : Fin (pathsLt Q m).length → k}
    (h : combPaths Q m c₁ = combPaths Q m c₂) : c₁ = c₂ := by
  funext j
  rw [← combPaths_get Q m c₁ j, ← combPaths_get Q m c₂ j, h]

lemma exists_combPaths_of_inTruncated {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    {f : PathAlgebra k Q} (hf : InTruncated m f) :
    ∃ c : Fin (pathsLt Q m).length → k, combPaths Q m c = f := by
  refine ⟨fun j => f ((pathsLt Q m).get j), ?_⟩
  ext p
  by_cases hp : p ∈ pathsLt Q m
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    rw [← hj, combPaths_get]
  · rw [combPaths_not_mem Q m _ hp]
    by_contra hfp
    exact hp ((mem_pathsLt_iff).mpr (hf p (Ne.symm hfp)))

lemma combPaths_zero {k : Type*} [Field k] (Q : FinQuiver) (m : Nat) :
    combPaths (k := k) Q m 0 = 0 := by
  ext p
  by_cases hp : p ∈ pathsLt Q m
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    rw [combPaths_get]
    rfl
  · rw [combPaths_not_mem Q m _ hp, Finsupp.zero_apply]

lemma combPaths_add {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (c₁ c₂ : Fin (pathsLt Q m).length → k) :
    combPaths Q m (c₁ + c₂) = combPaths Q m c₁ + combPaths Q m c₂ := by
  ext p
  rw [Finsupp.add_apply]
  by_cases hp : p ∈ pathsLt Q m
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    rw [← hj, combPaths_get, combPaths_get, combPaths_get]
    rfl
  · simp [combPaths_not_mem Q m _ hp]

lemma combPaths_smul {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (a : k) (c : Fin (pathsLt Q m).length → k) :
    combPaths Q m (a • c) = a • combPaths Q m c := by
  ext p
  rw [Finsupp.smul_apply]
  by_cases hp : p ∈ pathsLt Q m
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    rw [← hj, combPaths_get, combPaths_get]
    rfl
  · simp [combPaths_not_mem Q m _ hp]

lemma evalPathAlg_combPaths {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (c : Fin (pathsLt G.Q G.m).length → k) :
    evalPathAlg G.e G.x (combPaths G.Q G.m c) =
      ∑ j : Fin (pathsLt G.Q G.m).length, c j • evalPath G.e G.x ((pathsLt G.Q G.m).get j) := by
  unfold combPaths
  rw [evalPathAlg_list_sum, List.map_map, ← Fin.sum_univ_def]
  congr 1
  ext j
  simp [evalPathAlg_single]

lemma coord_eq_of_repr {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (a : A) (c : Fin D → k)
    (ha : a = ((List.finRange D).map fun i => c i • G.basis i).sum) :
    ∀ i : Fin D, G.coord a i = c i := by
  have hzero : ((List.finRange D).map fun i => (G.coord a i - c i) • G.basis i).sum = 0 := by
    rw [← Fin.sum_univ_def]
    simp only [sub_smul, Finset.sum_sub_distrib, Fin.sum_univ_def]
    rw [← G.coord_repr a, ← ha, sub_self]
  intro i
  exact sub_eq_zero.mp (G.coord_unique _ hzero i)

lemma coord_add {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (a b : A) :
    G.coord (a + b) = G.coord a + G.coord b := by
  funext i
  apply coord_eq_of_repr G (a + b) (G.coord a + G.coord b)
  rw [← Fin.sum_univ_def]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Fin.sum_univ_def]
  rw [← G.coord_repr a, ← G.coord_repr b]

lemma coord_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (c : k) (a : A) :
    G.coord (c • a) = c • G.coord a := by
  funext i
  apply coord_eq_of_repr G (c • a) (c • G.coord a)
  rw [← Fin.sum_univ_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Fin.sum_univ_def]
  rw [← G.coord_repr a]

lemma coord_zero {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) : G.coord 0 = 0 := by
  funext i
  exact coord_eq_of_repr G 0 0 (by simp [← Fin.sum_univ_def]) i

lemma coord_fin_sum {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) {n : Nat} (f : Fin n → A) (r : Fin D) :
    G.coord (∑ j, f j) r = ∑ j, G.coord (f j) r := by
  induction n with
  | zero => simp [coord_zero]
  | succ n ih =>
      simp only [Fin.sum_univ_succ, coord_add, Pi.add_apply, ih]

lemma eq_zero_iff_coord_eq_zero {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (a : A) :
    a = 0 ↔ ∀ r : Fin D, G.coord a r = 0 := by
  constructor
  · intro ha r
    rw [ha, coord_zero]
    rfl
  · intro hr
    rw [G.coord_repr a, ← Fin.sum_univ_def]
    apply Finset.sum_eq_zero
    intro r _
    rw [hr r, zero_smul]

lemma inMatrixKernel_iff_eval_combPaths {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) (c : Fin (pathsLt G.Q G.m).length → k) :
    InMatrixKernel G c ↔ evalPathAlg G.e G.x (combPaths G.Q G.m c) = 0 := by
  rw [eq_zero_iff_coord_eq_zero G, evalPathAlg_combPaths]
  constructor
  · intro hc r
    rw [coord_fin_sum]
    have hr := hc r
    rw [← Fin.sum_univ_def] at hr
    convert hr using 2 with j _
    rw [coord_smul, Pi.smul_apply, smul_eq_mul, mul_comm, evalMatrix]
  · intro hc r
    rw [← Fin.sum_univ_def]
    have hr := hc r
    rw [coord_fin_sum] at hr
    convert hr using 2 with j _
    rw [coord_smul, Pi.smul_apply, smul_eq_mul, mul_comm, evalMatrix]

end TruncationAndComb

section LinearBasisAndIdealGen

noncomputable def coordEquiv {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) : A ≃ₗ[k] (Fin D → k) where
  toFun := G.coord
  map_add' := coord_add G
  map_smul' := coord_smul G
  invFun c := ((List.finRange D).map fun i => c i • G.basis i).sum
  left_inv a := (G.coord_repr a).symm
  right_inv c := funext fun i => coord_eq_of_repr G _ c rfl i

noncomputable def evalTruncLin {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) : (Fin (pathsLt G.Q G.m).length → k) →ₗ[k] A where
  toFun c := evalPathAlg G.e G.x (combPaths G.Q G.m c)
  map_add' c₁ c₂ := by rw [combPaths_add, evalPathAlg_add]
  map_smul' a c := by rw [combPaths_smul, evalPathAlg_smul]; rfl

lemma evalTruncLin_surjective {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) : Function.Surjective (evalTruncLin G) := by
  intro a
  rcases exists_inTruncated_evalPathAlg_eq G a with ⟨f, hft, hfe⟩
  rcases exists_combPaths_of_inTruncated G.Q G.m hft with ⟨c, rfl⟩
  exact ⟨c, hfe⟩

noncomputable def pierceProj {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (u w : Fin Q.numVerts) :
    (Fin (pathsLt Q m).length → k) →ₗ[k] (Fin (pathsLt Q m).length → k) where
  toFun c j :=
    if ((pathsLt Q m).get j).src = u ∧ ((pathsLt Q m).get j).tgt = w then c j else 0
  map_add' c₁ c₂ := by
    ext j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a c := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma combPaths_pierceProj {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (u w : Fin Q.numVerts) (c : Fin (pathsLt Q m).length → k) :
    combPaths Q m (pierceProj Q m u w c) = pierceBlock u w (combPaths Q m c) := by
  ext p
  rw [pierceBlock_apply]
  by_cases hp : p ∈ pathsLt Q m
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    rw [← hj, combPaths_get, combPaths_get]
    rfl
  · simp [combPaths_not_mem Q m _ hp]

lemma sum_pierceProj {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (c : Fin (pathsLt Q m).length → k) :
    ∑ uw : Fin Q.numVerts × Fin Q.numVerts, pierceProj Q m uw.1 uw.2 c = c := by
  ext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single (((pathsLt Q m).get j).src, ((pathsLt Q m).get j).tgt)]
  · simp [pierceProj]
  · intro uw _ hne
    change (if ((pathsLt Q m).get j).src = uw.1 ∧ ((pathsLt Q m).get j).tgt = uw.2 then c j else 0) = 0
    rw [if_neg]
    intro h
    exact hne (Prod.ext h.1.symm h.2.symm)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

lemma pierceProj_idem {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    (u w : Fin Q.numVerts) (c : Fin (pathsLt Q m).length → k) :
    pierceProj Q m u w (pierceProj Q m u w c) = pierceProj Q m u w c := by
  ext j
  change (if ((pathsLt Q m).get j).src = u ∧ ((pathsLt Q m).get j).tgt = w then
      if ((pathsLt Q m).get j).src = u ∧ ((pathsLt Q m).get j).tgt = w then c j else 0
    else 0) =
    if ((pathsLt Q m).get j).src = u ∧ ((pathsLt Q m).get j).tgt = w then c j else 0
  split_ifs <;> rfl

lemma pierceProj_ne {k : Type*} [Field k] (Q : FinQuiver) (m : Nat)
    {uw₁ uw₂ : Fin Q.numVerts × Fin Q.numVerts} (hne : uw₁ ≠ uw₂)
    (c : Fin (pathsLt Q m).length → k) :
    pierceProj Q m uw₁.1 uw₁.2 (pierceProj Q m uw₂.1 uw₂.2 c) = 0 := by
  ext j
  change (if ((pathsLt Q m).get j).src = uw₁.1 ∧ ((pathsLt Q m).get j).tgt = uw₁.2 then
      if ((pathsLt Q m).get j).src = uw₂.1 ∧ ((pathsLt Q m).get j).tgt = uw₂.2 then c j else 0
    else 0) = 0
  split_ifs with h1 h2
  · exact absurd (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)) hne
  · rfl
  · rfl

lemma single_mem_ideal_of_ge {k : Type*} [Field k] {Q : FinQuiver} {m : Nat}
    {S : PathAlgebra k Q → Prop}
    (hS : ∀ q : QuiverPath Q, q ∈ pathsOfLength Q m → S (Finsupp.single q 1)) :
    ∀ l : Nat, ∀ p : QuiverPath Q, p.path.length = m + l →
      InTwoSidedIdealGen S (Finsupp.single p 1) := by
  intro l
  induction l with
  | zero =>
      intro p hp
      rw [Nat.add_zero] at hp
      exact .mem (hS p ((mem_pathsOfLength_iff m p).mpr hp))
  | succ l ih =>
      intro p hp
      rcases p with ⟨u, v, path⟩
      cases path with
      | nil => simp [QPath.length] at hp
      | cons a q =>
          simp only [QPath.length, Nat.add_assoc] at hp
          have hq_len : q.length = m + l := by omega
          let p_tail : QuiverPath Q := ⟨u, Q.src a, q⟩
          let p_head : QuiverPath Q := ⟨Q.src a, Q.tgt a, .cons a (.nil (Q.src a))⟩
          have hmul : pathMul (Finsupp.single p_head (1 : k)) (Finsupp.single p_tail 1) =
              Finsupp.single ⟨u, Q.tgt a, .cons a q⟩ 1 := by
            rw [pathMul_single_single]
            have hs : p_head.src = p_tail.tgt := rfl
            rw [dif_pos hs, one_mul]
            congr 1
          rw [← hmul]
          exact .mul_left _ (ih p_tail hq_len)

lemma part5_construction {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : Nat}
    (G : BasicGabrielDatum k A D) :
    let phi : PathAlgebra k G.Q → A := evalPathAlg G.e G.x
    let I : PathAlgebra k G.Q → Prop := fun f => phi f = 0
    ∃ (s : Nat) (B0 : Fin s → PathAlgebra k G.Q),
      s + D = (pathsLt G.Q G.m).length ∧
      (∀ t : Fin s, I (B0 t) ∧ InTruncated G.m (B0 t) ∧
        (∃ u w : Fin G.Q.numVerts, pierceBlock u w (B0 t) = B0 t)) ∧
      (∀ f : PathAlgebra k G.Q, I f → InTruncated G.m f →
        ∃! c : Fin s → k,
          f = ((List.finRange s).map fun t => c t • B0 t).sum) ∧
      (∀ f : PathAlgebra k G.Q, I f →
        ∃! cf : (Fin s → k) × PathAlgebra k G.Q,
          InArrowIdealPow G.m cf.2 ∧
          f = ((List.finRange s).map fun t => cf.1 t • B0 t).sum + cf.2) ∧
      (∀ f : PathAlgebra k G.Q,
        I f ↔ InTwoSidedIdealGen
          (fun g => (∃ t : Fin s, g = B0 t) ∨
                    (∃ p : QuiverPath G.Q, p ∈ pathsOfLength G.Q G.m ∧ g = Finsupp.single p 1))
          f) := by
  classical
  let N := (pathsLt G.Q G.m).length
  let T := evalTruncLin G
  let K : Submodule k (Fin N → k) := LinearMap.ker T
  haveI : FiniteDimensional k A := (coordEquiv G).symm.finiteDimensional
  have hdimA : Module.finrank k A = D :=
    (coordEquiv G).finrank_eq.trans (Module.finrank_fin_fun k)
  have hrange : LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.mpr (evalTruncLin_surjective G)
  have hRN := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, finrank_top, hdimA, Module.finrank_fin_fun k] at hRN
  let Kblock (uw : Fin G.Q.numVerts × Fin G.Q.numVerts) : Submodule k (Fin N → k) :=
    K ⊓ LinearMap.ker (LinearMap.id - pierceProj G.Q G.m uw.1 uw.2)
  have mem_Kblock {uw : Fin G.Q.numVerts × Fin G.Q.numVerts} {c : Fin N → k} :
      c ∈ Kblock uw ↔ c ∈ K ∧ pierceProj G.Q G.m uw.1 uw.2 c = c := by
    simp only [Kblock, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  let d (uw : Fin G.Q.numVerts × Fin G.Q.numVerts) : Nat := Module.finrank k (Kblock uw)
  let b (uw : Fin G.Q.numVerts × Fin G.Q.numVerts) : Module.Basis (Fin (d uw)) k (Kblock uw) :=
    Module.finBasis k (Kblock uw)
  let s := Fintype.card (Σ uw : Fin G.Q.numVerts × Fin G.Q.numVerts, Fin (d uw))
  let e : (Σ uw : Fin G.Q.numVerts × Fin G.Q.numVerts, Fin (d uw)) ≃ Fin s :=
    Fintype.equivFin _
  let B0_vec (t : Fin s) : Fin N → k := (b (e.symm t).1 (e.symm t).2 : Fin N → k)
  let B0 (t : Fin s) : PathAlgebra k G.Q := combPaths G.Q G.m (B0_vec t)
  have hB0_vec_mem : ∀ t : Fin s, B0_vec t ∈ Kblock (e.symm t).1 := fun t =>
    (b (e.symm t).1 (e.symm t).2).2
  have hB0_vec_ker : ∀ t : Fin s, B0_vec t ∈ K := fun t => (mem_Kblock.mp (hB0_vec_mem t)).1
  have hB0_vec_proj : ∀ t : Fin s,
      pierceProj G.Q G.m (e.symm t).1.1 (e.symm t).1.2 (B0_vec t) = B0_vec t := fun t =>
    (mem_Kblock.mp (hB0_vec_mem t)).2
  have hproj_ker : ∀ uw : Fin G.Q.numVerts × Fin G.Q.numVerts, ∀ c ∈ K,
      pierceProj G.Q G.m uw.1 uw.2 c ∈ K := by
    intro uw c hc
    change evalPathAlg G.e G.x (combPaths G.Q G.m (pierceProj G.Q G.m uw.1 uw.2 c)) = 0
    rw [combPaths_pierceProj, evalPathAlg_pierceBlock]
    have hc0 : evalPathAlg G.e G.x (combPaths G.Q G.m c) = 0 := hc
    rw [hc0, mul_zero, zero_mul]
  have hproj_block : ∀ uw : Fin G.Q.numVerts × Fin G.Q.numVerts, ∀ c ∈ K,
      pierceProj G.Q G.m uw.1 uw.2 c ∈ Kblock uw := fun uw c hc =>
    mem_Kblock.mpr ⟨hproj_ker uw c hc, pierceProj_idem G.Q G.m uw.1 uw.2 c⟩
  have huniq_vec : ∀ c ∈ K, ∃! α : Fin s → k, c = ∑ t : Fin s, α t • B0_vec t := by
    intro c hc
    let α₀ : Fin s → k := fun t =>
      (b (e.symm t).1).repr ⟨pierceProj G.Q G.m (e.symm t).1.1 (e.symm t).1.2 c,
        hproj_block (e.symm t).1 c hc⟩ (e.symm t).2
    refine ⟨α₀, ?_, ?_⟩
    · dsimp only
      have hsum_eq : ∑ t : Fin s, α₀ t • B0_vec t =
          ∑ p : Σ uw : Fin G.Q.numVerts × Fin G.Q.numVerts, Fin (d uw),
            (b p.1).repr ⟨pierceProj G.Q G.m p.1.1 p.1.2 c, hproj_block p.1 c hc⟩ p.2 •
              (b p.1 p.2 : Fin N → k) := by
        rw [← e.symm.sum_comp]
      rw [hsum_eq, Fintype.sum_sigma]
      have hinner : ∀ uw : Fin G.Q.numVerts × Fin G.Q.numVerts,
          (∑ i : Fin (d uw),
            (b uw).repr ⟨pierceProj G.Q G.m uw.1 uw.2 c, hproj_block uw c hc⟩ i •
              (b uw i : Fin N → k)) = pierceProj G.Q G.m uw.1 uw.2 c := by
        intro uw
        have hrepr := (b uw).sum_repr
          ⟨pierceProj G.Q G.m uw.1 uw.2 c, hproj_block uw c hc⟩
        have hval : (↑(∑ i : Fin (d uw),
            (b uw).repr ⟨pierceProj G.Q G.m uw.1 uw.2 c, hproj_block uw c hc⟩ i • b uw i) :
            Fin N → k) = pierceProj G.Q G.m uw.1 uw.2 c :=
          congrArg Subtype.val hrepr
        simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] using hval
      simp_rw [hinner]
      exact (sum_pierceProj G.Q G.m c).symm
    · intro α hα
      funext t
      have hproj_t : pierceProj G.Q G.m (e.symm t).1.1 (e.symm t).1.2 c =
          ∑ i : Fin (d (e.symm t).1), α (e ⟨(e.symm t).1, i⟩) •
            (b (e.symm t).1 i : Fin N → k) := by
        rw [hα, map_sum]
        have hsum_sig : ∑ t' : Fin s,
            pierceProj G.Q G.m (e.symm t).1.1 (e.symm t).1.2 (α t' • B0_vec t') =
            ∑ p : Σ uw : Fin G.Q.numVerts × Fin G.Q.numVerts, Fin (d uw),
              pierceProj G.Q G.m (e.symm t).1.1 (e.symm t).1.2
                (α (e p) • (b p.1 p.2 : Fin N → k)) := by
          rw [← e.symm.sum_comp]
          congr 1
          ext p
          simp [B0_vec]
        rw [hsum_sig, Fintype.sum_sigma]
        rw [Finset.sum_eq_single (e.symm t).1]
        · congr 1
          ext i
          dsimp only
          rw [map_smul, (mem_Kblock.mp (b (e.symm t).1 i).2).2]
        · intro uw _ hne
          apply Finset.sum_eq_zero
          intro i _
          rw [map_smul]
          have hmem := (mem_Kblock.mp (b uw i).2).2
          rw [← hmem, pierceProj_ne G.Q G.m (Ne.symm hne), smul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hsub_eq : (⟨pierceProj G.Q G.m (e.symm t).1.1 (e.symm t).1.2 c,
          hproj_block (e.symm t).1 c hc⟩ : Kblock (e.symm t).1) =
          ∑ i : Fin (d (e.symm t).1), α (e ⟨(e.symm t).1, i⟩) • b (e.symm t).1 i := by
        ext j
        simpa [Finset.sum_apply] using congrFun hproj_t j
      have hrepr_apply := congrArg (fun x => (b (e.symm t).1).repr x (e.symm t).2) hsub_eq
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply] at hrepr_apply
      rw [Finset.sum_eq_single (e.symm t).2] at hrepr_apply
      · simp only [↓reduceIte, mul_one] at hrepr_apply
        simpa [α₀] using hrepr_apply.symm
      · intro i _ hne
        rw [if_neg hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  let B0_sub : Fin s → K := fun t => ⟨B0_vec t, hB0_vec_ker t⟩
  have hli : LinearIndependent k B0_sub := by
    rw [Fintype.linearIndependent_iff]
    intro α hα t
    have hα' : (0 : Fin N → k) = ∑ t', α t' • B0_vec t' := by
      have := congrArg Subtype.val hα
      simpa [B0_sub] using this.symm
    have h0' : (0 : Fin N → k) = ∑ t', (0 : Fin s → k) t' • B0_vec t' := by simp
    have hu := (huniq_vec 0 K.zero_mem).unique hα' h0'
    exact congrFun hu t
  have hsp : ⊤ ≤ Submodule.span k (Set.range B0_sub) := by
    rintro ⟨c, hc⟩ _
    rcases (huniq_vec c hc).exists with ⟨α, hα⟩
    have hc_eq : (⟨c, hc⟩ : K) = ∑ t : Fin s, α t • B0_sub t := by
      ext j
      simpa [B0_sub, Finset.sum_apply] using congrFun hα j
    rw [hc_eq]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  let bK : Module.Basis (Fin s) k K := Module.Basis.mk hli hsp
  have hdimK : Module.finrank k K = s :=
    (Module.finrank_eq_card_basis bK).trans (Fintype.card_fin s)
  refine ⟨s, B0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdimK, add_comm]
    exact hRN
  · intro t
    refine ⟨hB0_vec_ker t, inTruncated_combPaths G.Q G.m (B0_vec t),
      (e.symm t).1.1, (e.symm t).1.2, ?_⟩
    rw [← combPaths_pierceProj, hB0_vec_proj t]
  · intro f hf hft
    rcases exists_combPaths_of_inTruncated G.Q G.m hft with ⟨c, rfl⟩
    have hcK : c ∈ K := hf
    rcases huniq_vec c hcK with ⟨α, hα_eq, hα_uniq⟩
    refine ⟨α, ?_, ?_⟩
    · dsimp only
      rw [← Fin.sum_univ_def]
      conv_lhs => rw [hα_eq]
      induction (Finset.univ : Finset (Fin s)) using Finset.induction with
      | empty => simp [combPaths_zero]
      | @insert t S ht ih =>
          rw [Finset.sum_insert ht, Finset.sum_insert ht, combPaths_add, combPaths_smul, ih]
    · intro α' hα'
      apply hα_uniq
      apply combPaths_inj G.Q G.m
      rw [hα', ← Fin.sum_univ_def]
      induction (Finset.univ : Finset (Fin s)) using Finset.induction with
      | empty => simp [combPaths_zero]
      | @insert t S ht ih =>
          rw [Finset.sum_insert ht, Finset.sum_insert ht, combPaths_add, combPaths_smul, ih]
  · intro f hf
    have hft : evalPathAlg G.e G.x (truncPart G.m f) = 0 := by
      have htail : evalPathAlg G.e G.x (tailPart G.m f) = 0 :=
        ker_of_inArrowIdealPow_m G (inArrowIdealPow_tailPart G.m f)
      have hsum := evalPathAlg_add G.e G.x (truncPart G.m f) (tailPart G.m f)
      rw [truncPart_add_tailPart, hf, htail, add_zero] at hsum
      exact hsum.symm
    have htr := inTruncated_truncPart G.m f
    have huniq_trunc : ∀ α : Fin s → k,
        InTruncated G.m ((List.finRange s).map fun t => α t • B0 t).sum := by
      intro α p hp
      rw [finsupp_list_sum_apply, List.map_map, ← Fin.sum_univ_def] at hp
      by_contra hnot
      apply hp
      apply Finset.sum_eq_zero
      intro t _
      dsimp [Function.comp]
      have hB0_zero : B0 t p = 0 := by
        by_contra hnz
        exact hnot (inTruncated_combPaths G.Q G.m (B0_vec t) p hnz)
      rw [hB0_zero, mul_zero]
    have hEx : ∃! c : Fin s → k,
        truncPart G.m f = ((List.finRange s).map fun t => c t • B0 t).sum := by
      rcases exists_combPaths_of_inTruncated G.Q G.m htr with ⟨c, hcf⟩
      have hcK : c ∈ K := by
        change evalPathAlg G.e G.x (combPaths G.Q G.m c) = 0
        rw [hcf]
        exact hft
      rcases huniq_vec c hcK with ⟨α, hα_eq, hα_uniq⟩
      refine ⟨α, ?_, ?_⟩
      · dsimp only
        rw [← hcf, ← Fin.sum_univ_def]
        conv_lhs => rw [hα_eq]
        induction (Finset.univ : Finset (Fin s)) using Finset.induction with
        | empty => simp [combPaths_zero]
        | @insert t S ht ih =>
            rw [Finset.sum_insert ht, Finset.sum_insert ht, combPaths_add, combPaths_smul, ih]
      · intro α' hα'
        apply hα_uniq
        apply combPaths_inj G.Q G.m
        rw [hcf, hα', ← Fin.sum_univ_def]
        induction (Finset.univ : Finset (Fin s)) using Finset.induction with
        | empty => simp [combPaths_zero]
        | @insert t S ht ih =>
            rw [Finset.sum_insert ht, Finset.sum_insert ht, combPaths_add, combPaths_smul, ih]
    rcases hEx with ⟨c, hc_eq, hc_uniq⟩
    refine ⟨(c, tailPart G.m f), ⟨inArrowIdealPow_tailPart G.m f, ?_⟩, ?_⟩
    · rw [← hc_eq, truncPart_add_tailPart]
    · rintro ⟨c', g₂⟩ ⟨hg₂, hfg⟩
      rcases trunc_tail_unique (huniq_trunc c') hg₂ hfg with ⟨h1, h2⟩
      have hc' : c' = c := hc_uniq c' h1.symm
      subst hc'
      rw [← h2]
  · intro f
    let S : PathAlgebra k G.Q → Prop := fun g =>
      (∃ t : Fin s, g = B0 t) ∨
      (∃ p : QuiverPath G.Q, p ∈ pathsOfLength G.Q G.m ∧ g = Finsupp.single p 1)
    constructor
    · intro hf
      have hft : evalPathAlg G.e G.x (truncPart G.m f) = 0 := by
        have htail : evalPathAlg G.e G.x (tailPart G.m f) = 0 :=
          ker_of_inArrowIdealPow_m G (inArrowIdealPow_tailPart G.m f)
        have hsum := evalPathAlg_add G.e G.x (truncPart G.m f) (tailPart G.m f)
        rw [truncPart_add_tailPart, hf, htail, add_zero] at hsum
        exact hsum.symm
      rcases exists_combPaths_of_inTruncated G.Q G.m (inTruncated_truncPart G.m f) with ⟨c, hcf⟩
      have hcK : c ∈ K := by
        change evalPathAlg G.e G.x (combPaths G.Q G.m c) = 0
        rw [hcf]
        exact hft
      rcases (huniq_vec c hcK).exists with ⟨α, hα⟩
      have htrunc_gen : InTwoSidedIdealGen S (truncPart G.m f) := by
        have hsum_eq : truncPart G.m f = ∑ t : Fin s, α t • B0 t := by
          rw [← hcf]
          conv_lhs => rw [hα]
          induction (Finset.univ : Finset (Fin s)) using Finset.induction with
          | empty => simp [combPaths_zero]
          | @insert t T ht ih =>
              rw [Finset.sum_insert ht, Finset.sum_insert ht, combPaths_add, combPaths_smul, ih]
        rw [hsum_eq]
        induction (Finset.univ : Finset (Fin s)) using Finset.induction with
        | empty => simp [InTwoSidedIdealGen.zero]
        | @insert t T ht ih =>
            rw [Finset.sum_insert ht]
            exact .add (.smul _ (.mem (Or.inl ⟨t, rfl⟩))) ih
      have htail_gen : InTwoSidedIdealGen S (tailPart G.m f) := by
        have hsum_tail : tailPart G.m f =
            (tailPart G.m f).sum fun p d => d • Finsupp.single p 1 := by
          conv_lhs => rw [← Finsupp.sum_single (tailPart G.m f)]
          congr 1
          ext p d
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsum_tail, Finsupp.sum]
        refine Finset.sum_induction _ (InTwoSidedIdealGen S) (fun _ _ ha hb => .add ha hb) .zero ?_
        intro p hp
        apply InTwoSidedIdealGen.smul
        have hpm : G.m ≤ p.path.length :=
          inArrowIdealPow_tailPart G.m f p (Finsupp.mem_support_iff.mp hp)
        obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hpm
        exact single_mem_ideal_of_ge (fun q hq => Or.inr ⟨q, hq, rfl⟩) l p hl
      rw [← truncPart_add_tailPart G.m f]
      exact .add htrunc_gen htail_gen
    · intro hgen
      induction hgen with
      | mem hS =>
          dsimp only
          rcases hS with ⟨t, rfl⟩ | ⟨p, hp, rfl⟩
          · exact hB0_vec_ker t
          · rw [evalPathAlg_single, evalPath_eq_zero_of_le G, smul_zero]
            rw [(mem_pathsOfLength_iff G.m p).mp hp]
      | zero => exact evalPathAlg_zero G.e G.x
      | add _ _ ih₁ ih₂ =>
          dsimp only at ih₁ ih₂ ⊢
          rw [evalPathAlg_add, ih₁, ih₂, add_zero]
      | smul c _ ih =>
          dsimp only at ih ⊢
          rw [evalPathAlg_smul, ih, smul_zero]
      | mul_left g _ ih =>
          dsimp only at ih ⊢
          rw [evalPathAlg_pathMul, ih, mul_zero]
      | mul_right g _ ih =>
          dsimp only at ih ⊢
          rw [evalPathAlg_pathMul, ih, zero_mul]

end LinearBasisAndIdealGen

end OMA.P_mo_139418

theorem OMA.solution : type_of% @OMA.S_mo_139418.main := by
  intro k A _ _ _ D G
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨OMA.P_mo_139418.evalPathAlg_zero G.e G.x,
      OMA.P_mo_139418.evalPathAlg_add G.e G.x,
      OMA.P_mo_139418.evalPathAlg_smul G.e G.x,
      OMA.P_mo_139418.evalPathAlg_pathOne G,
      OMA.P_mo_139418.evalPathAlg_pathMul G,
      ?_, ?_⟩
    · intro a
      rcases OMA.P_mo_139418.exists_inTruncated_evalPathAlg_eq G a with ⟨f, _, hf⟩
      exact ⟨f, hf⟩
    · refine ⟨⟨G.m, G.m_ge_two, fun f hf => OMA.P_mo_139418.ker_of_inArrowIdealPow_m G hf⟩,
        fun f hf => OMA.P_mo_139418.inArrowIdealPow_two_of_ker G hf⟩
  · constructor
    · intro f hf
      refine ⟨(OMA.P_mo_139418.truncPart G.m f, OMA.P_mo_139418.tailPart G.m f), ?_, ?_⟩
      · refine ⟨?_, OMA.P_mo_139418.inTruncated_truncPart G.m f,
          OMA.P_mo_139418.inArrowIdealPow_tailPart G.m f,
          (OMA.P_mo_139418.truncPart_add_tailPart G.m f).symm⟩
        have htail : evalPathAlg G.e G.x (OMA.P_mo_139418.tailPart G.m f) = 0 :=
          OMA.P_mo_139418.ker_of_inArrowIdealPow_m G (OMA.P_mo_139418.inArrowIdealPow_tailPart G.m f)
        have hsum := OMA.P_mo_139418.evalPathAlg_add G.e G.x
          (OMA.P_mo_139418.truncPart G.m f) (OMA.P_mo_139418.tailPart G.m f)
        rw [OMA.P_mo_139418.truncPart_add_tailPart, hf, htail, add_zero] at hsum
        exact hsum.symm
      · rintro ⟨g₁, g₂⟩ ⟨_, hg₁t, hg₂p, hfg⟩
        rcases OMA.P_mo_139418.trunc_tail_unique hg₁t hg₂p hfg with ⟨h1, h2⟩
        exact Prod.ext h1 h2
    · intro f₁ f₂ hf₁ _ hf₂
      rw [OMA.P_mo_139418.evalPathAlg_add, hf₁,
        OMA.P_mo_139418.ker_of_inArrowIdealPow_m G hf₂, add_zero]
  · intro f hft
    constructor
    · constructor
      · intro hf u w
        rw [OMA.P_mo_139418.evalPathAlg_pierceBlock, hf, mul_zero, zero_mul]
      · intro hp
        have hsum : ∑ w : Fin G.Q.numVerts, ∑ u : Fin G.Q.numVerts,
            evalPathAlg G.e G.x (pierceBlock u w f) = evalPathAlg G.e G.x f := by
          simp_rw [OMA.P_mo_139418.evalPathAlg_pierceBlock, ← Finset.mul_sum, ← Finset.sum_mul,
            Fin.sum_univ_def, G.e_sum, one_mul, mul_one]
        rw [← hsum]
        apply Finset.sum_eq_zero
        intro w _
        apply Finset.sum_eq_zero
        intro u _
        exact hp u w
    · intro hf p hp
      exact ⟨OMA.P_mo_139418.inArrowIdealPow_two_of_ker G hf p hp, hft p hp⟩
  · refine ⟨?_, fun _ _ h => OMA.P_mo_139418.combPaths_inj G.Q G.m h, ?_⟩
    · intro c
      rw [OMA.P_mo_139418.inMatrixKernel_iff_eval_combPaths G c]
      exact ⟨fun h => ⟨h, OMA.P_mo_139418.inTruncated_combPaths G.Q G.m c⟩, fun h => h.1⟩
    · intro f hf hft
      rcases OMA.P_mo_139418.exists_combPaths_of_inTruncated G.Q G.m hft with ⟨c, rfl⟩
      exact ⟨c, (OMA.P_mo_139418.inMatrixKernel_iff_eval_combPaths G c).mpr hf, rfl⟩
  · exact OMA.P_mo_139418.part5_construction G
