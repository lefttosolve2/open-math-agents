import OMAStatements.S_mo_391547

/-!
Independent finite kernel certificates for the exact n≤7 target.
The general identity is known: Per Alexandersson and Olivia Nabawanda,
Peaks are preserved under run-sorting, ECA2:1(2022)S2R2,
DOI10.54550/ECA2022V2S1R2, arXiv2104.04220.
Formal statement: @zarnab222-dev, PR118651.
-/

namespace D8RunSort
open OMA.S_mo_391547

def agrees (n k : ℕ) : Prop :=
  ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length=k)).length =
    ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length=k)).length

instance (n k : ℕ) : Decidable (agrees n k) := inferInstanceAs (Decidable (_ = _))

lemma peaks_length (p : List ℕ) : (peaks p).length ≤ p.length := by
  induction p with
  | nil => simp [peaks]
  | cons a l ih =>
    cases l with
    | nil => simp [peaks]
    | cons b t =>
      cases t with
      | nil => simp [peaks]
      | cons c t =>
        rw [peaks]
        split_ifs <;> simp only [List.length_append,List.length_singleton,List.length_nil,List.length_cons] at * <;> omega

lemma flatten_runs (p : List ℕ) : (runs p).flatten=p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    have h : (runs (a::l)).flatten=a::(runs l).flatten := by
      cases hr : runs l with
      | nil => simp [runs,hr]
      | cons r rs =>
        cases r with
        | nil => simp [runs,hr]
        | cons b t =>
          by_cases hab : a<b <;> simp [runs,hr,hab]
    rw [h,ih]

lemma runsort_length (p : List ℕ) : (runsort p).length=p.length := by
  have h := (List.perm_insertionSort (fun r s : List ℕ => r.headD 0 ≤ s.headD 0) (runs p)).flatten.length_eq
  simpa only [runsort,flatten_runs] using h

lemma cert0 : ∀ k : Fin 8, agrees 0 k.val := by decide

lemma cert1 : ∀ k : Fin 8, agrees 1 k.val := by decide

lemma cert2 : ∀ k : Fin 8, agrees 2 k.val := by decide

lemma cert3 : ∀ k : Fin 8, agrees 3 k.val := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert4 : ∀ k : Fin 8, agrees 4 k.val := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert5 : ∀ k : Fin 8, agrees 5 k.val := by decide

def countBefore (n k : ℕ) : ℕ :=
  ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length=k)).length

def countAfter (n k : ℕ) : ℕ :=
  ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length=k)).length

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_0 : countBefore 6 0 = 32 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_0 : countAfter 6 0 = 32 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_1 : countBefore 6 1 = 416 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_1 : countAfter 6 1 = 416 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_2 : countBefore 6 2 = 272 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_2 : countAfter 6 2 = 272 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_3 : countBefore 6 3 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_3 : countAfter 6 3 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_4 : countBefore 6 4 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_4 : countAfter 6 4 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_5 : countBefore 6 5 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_5 : countAfter 6 5 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_6 : countBefore 6 6 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_6 : countAfter 6 6 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countBefore6_7 : countBefore 6 7 = 0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma countAfter6_7 : countAfter 6 7 = 0 := by decide

lemma cert6 (k : Fin 8) : agrees 6 k.val := by
  fin_cases k
  · exact (countBefore6_0).trans (countAfter6_0).symm
  · exact (countBefore6_1).trans (countAfter6_1).symm
  · exact (countBefore6_2).trans (countAfter6_2).symm
  · exact (countBefore6_3).trans (countAfter6_3).symm
  · exact (countBefore6_4).trans (countAfter6_4).symm
  · exact (countBefore6_5).trans (countAfter6_5).symm
  · exact (countBefore6_6).trans (countAfter6_6).symm
  · exact (countBefore6_7).trans (countAfter6_7).symm

def block0 : List (List ℕ) := [[2,3,4,5,6,7],[3,2,4,5,6,7],[3,4,2,5,6,7],[3,4,5,2,6,7],[3,4,5,6,2,7],[3,4,5,6,7,2],[2,4,3,5,6,7],[4,2,3,5,6,7],[4,3,2,5,6,7],[4,3,5,2,6,7],[4,3,5,6,2,7],[4,3,5,6,7,2],[2,4,5,3,6,7],[4,2,5,3,6,7],[4,5,2,3,6,7],[4,5,3,2,6,7],[4,5,3,6,2,7],[4,5,3,6,7,2],[2,4,5,6,3,7],[4,2,5,6,3,7],[4,5,2,6,3,7],[4,5,6,2,3,7],[4,5,6,3,2,7],[4,5,6,3,7,2],[2,4,5,6,7,3],[4,2,5,6,7,3],[4,5,2,6,7,3],[4,5,6,2,7,3],[4,5,6,7,2,3],[4,5,6,7,3,2],[2,3,5,4,6,7],[3,2,5,4,6,7],[3,5,2,4,6,7],[3,5,4,2,6,7],[3,5,4,6,2,7],[3,5,4,6,7,2],[2,5,3,4,6,7],[5,2,3,4,6,7],[5,3,2,4,6,7],[5,3,4,2,6,7],[5,3,4,6,2,7],[5,3,4,6,7,2],[2,5,4,3,6,7],[5,2,4,3,6,7],[5,4,2,3,6,7],[5,4,3,2,6,7],[5,4,3,6,2,7],[5,4,3,6,7,2],[2,5,4,6,3,7],[5,2,4,6,3,7],[5,4,2,6,3,7],[5,4,6,2,3,7],[5,4,6,3,2,7],[5,4,6,3,7,2],[2,5,4,6,7,3],[5,2,4,6,7,3],[5,4,2,6,7,3],[5,4,6,2,7,3],[5,4,6,7,2,3],[5,4,6,7,3,2]]

def hb0 : Fin 8 → ℕ := ![16,200,192,12,0,0,0,0]
def ha0 : Fin 8 → ℕ := ![8,170,224,18,0,0,0,0]

def block1 : List (List ℕ) := [[2,3,5,6,4,7],[3,2,5,6,4,7],[3,5,2,6,4,7],[3,5,6,2,4,7],[3,5,6,4,2,7],[3,5,6,4,7,2],[2,5,3,6,4,7],[5,2,3,6,4,7],[5,3,2,6,4,7],[5,3,6,2,4,7],[5,3,6,4,2,7],[5,3,6,4,7,2],[2,5,6,3,4,7],[5,2,6,3,4,7],[5,6,2,3,4,7],[5,6,3,2,4,7],[5,6,3,4,2,7],[5,6,3,4,7,2],[2,5,6,4,3,7],[5,2,6,4,3,7],[5,6,2,4,3,7],[5,6,4,2,3,7],[5,6,4,3,2,7],[5,6,4,3,7,2],[2,5,6,4,7,3],[5,2,6,4,7,3],[5,6,2,4,7,3],[5,6,4,2,7,3],[5,6,4,7,2,3],[5,6,4,7,3,2],[2,3,5,6,7,4],[3,2,5,6,7,4],[3,5,2,6,7,4],[3,5,6,2,7,4],[3,5,6,7,2,4],[3,5,6,7,4,2],[2,5,3,6,7,4],[5,2,3,6,7,4],[5,3,2,6,7,4],[5,3,6,2,7,4],[5,3,6,7,2,4],[5,3,6,7,4,2],[2,5,6,3,7,4],[5,2,6,3,7,4],[5,6,2,3,7,4],[5,6,3,2,7,4],[5,6,3,7,2,4],[5,6,3,7,4,2],[2,5,6,7,3,4],[5,2,6,7,3,4],[5,6,2,7,3,4],[5,6,7,2,3,4],[5,6,7,3,2,4],[5,6,7,3,4,2],[2,5,6,7,4,3],[5,2,6,7,4,3],[5,6,2,7,4,3],[5,6,7,2,4,3],[5,6,7,4,2,3],[5,6,7,4,3,2]]

def hb1 : Fin 8 → ℕ := ![0,128,264,28,0,0,0,0]
def ha1 : Fin 8 → ℕ := ![8,158,232,22,0,0,0,0]

def block2 : List (List ℕ) := [[2,3,4,6,5,7],[3,2,4,6,5,7],[3,4,2,6,5,7],[3,4,6,2,5,7],[3,4,6,5,2,7],[3,4,6,5,7,2],[2,4,3,6,5,7],[4,2,3,6,5,7],[4,3,2,6,5,7],[4,3,6,2,5,7],[4,3,6,5,2,7],[4,3,6,5,7,2],[2,4,6,3,5,7],[4,2,6,3,5,7],[4,6,2,3,5,7],[4,6,3,2,5,7],[4,6,3,5,2,7],[4,6,3,5,7,2],[2,4,6,5,3,7],[4,2,6,5,3,7],[4,6,2,5,3,7],[4,6,5,2,3,7],[4,6,5,3,2,7],[4,6,5,3,7,2],[2,4,6,5,7,3],[4,2,6,5,7,3],[4,6,2,5,7,3],[4,6,5,2,7,3],[4,6,5,7,2,3],[4,6,5,7,3,2],[2,3,6,4,5,7],[3,2,6,4,5,7],[3,6,2,4,5,7],[3,6,4,2,5,7],[3,6,4,5,2,7],[3,6,4,5,7,2],[2,6,3,4,5,7],[6,2,3,4,5,7],[6,3,2,4,5,7],[6,3,4,2,5,7],[6,3,4,5,2,7],[6,3,4,5,7,2],[2,6,4,3,5,7],[6,2,4,3,5,7],[6,4,2,3,5,7],[6,4,3,2,5,7],[6,4,3,5,2,7],[6,4,3,5,7,2],[2,6,4,5,3,7],[6,2,4,5,3,7],[6,4,2,5,3,7],[6,4,5,2,3,7],[6,4,5,3,2,7],[6,4,5,3,7,2],[2,6,4,5,7,3],[6,2,4,5,7,3],[6,4,2,5,7,3],[6,4,5,2,7,3],[6,4,5,7,2,3],[6,4,5,7,3,2]]

def hb2 : Fin 8 → ℕ := ![8,164,228,20,0,0,0,0]
def ha2 : Fin 8 → ℕ := ![0,162,238,20,0,0,0,0]

def block3 : List (List ℕ) := [[2,3,6,5,4,7],[3,2,6,5,4,7],[3,6,2,5,4,7],[3,6,5,2,4,7],[3,6,5,4,2,7],[3,6,5,4,7,2],[2,6,3,5,4,7],[6,2,3,5,4,7],[6,3,2,5,4,7],[6,3,5,2,4,7],[6,3,5,4,2,7],[6,3,5,4,7,2],[2,6,5,3,4,7],[6,2,5,3,4,7],[6,5,2,3,4,7],[6,5,3,2,4,7],[6,5,3,4,2,7],[6,5,3,4,7,2],[2,6,5,4,3,7],[6,2,5,4,3,7],[6,5,2,4,3,7],[6,5,4,2,3,7],[6,5,4,3,2,7],[6,5,4,3,7,2],[2,6,5,4,7,3],[6,2,5,4,7,3],[6,5,2,4,7,3],[6,5,4,2,7,3],[6,5,4,7,2,3],[6,5,4,7,3,2],[2,3,6,5,7,4],[3,2,6,5,7,4],[3,6,2,5,7,4],[3,6,5,2,7,4],[3,6,5,7,2,4],[3,6,5,7,4,2],[2,6,3,5,7,4],[6,2,3,5,7,4],[6,3,2,5,7,4],[6,3,5,2,7,4],[6,3,5,7,2,4],[6,3,5,7,4,2],[2,6,5,3,7,4],[6,2,5,3,7,4],[6,5,2,3,7,4],[6,5,3,2,7,4],[6,5,3,7,2,4],[6,5,3,7,4,2],[2,6,5,7,3,4],[6,2,5,7,3,4],[6,5,2,7,3,4],[6,5,7,2,3,4],[6,5,7,3,2,4],[6,5,7,3,4,2],[2,6,5,7,4,3],[6,2,5,7,4,3],[6,5,2,7,4,3],[6,5,7,2,4,3],[6,5,7,4,2,3],[6,5,7,4,3,2]]

def hb3 : Fin 8 → ℕ := ![8,164,228,20,0,0,0,0]
def ha3 : Fin 8 → ℕ := ![0,122,270,28,0,0,0,0]

def block4 : List (List ℕ) := [[2,3,4,6,7,5],[3,2,4,6,7,5],[3,4,2,6,7,5],[3,4,6,2,7,5],[3,4,6,7,2,5],[3,4,6,7,5,2],[2,4,3,6,7,5],[4,2,3,6,7,5],[4,3,2,6,7,5],[4,3,6,2,7,5],[4,3,6,7,2,5],[4,3,6,7,5,2],[2,4,6,3,7,5],[4,2,6,3,7,5],[4,6,2,3,7,5],[4,6,3,2,7,5],[4,6,3,7,2,5],[4,6,3,7,5,2],[2,4,6,7,3,5],[4,2,6,7,3,5],[4,6,2,7,3,5],[4,6,7,2,3,5],[4,6,7,3,2,5],[4,6,7,3,5,2],[2,4,6,7,5,3],[4,2,6,7,5,3],[4,6,2,7,5,3],[4,6,7,2,5,3],[4,6,7,5,2,3],[4,6,7,5,3,2],[2,3,6,4,7,5],[3,2,6,4,7,5],[3,6,2,4,7,5],[3,6,4,2,7,5],[3,6,4,7,2,5],[3,6,4,7,5,2],[2,6,3,4,7,5],[6,2,3,4,7,5],[6,3,2,4,7,5],[6,3,4,2,7,5],[6,3,4,7,2,5],[6,3,4,7,5,2],[2,6,4,3,7,5],[6,2,4,3,7,5],[6,4,2,3,7,5],[6,4,3,2,7,5],[6,4,3,7,2,5],[6,4,3,7,5,2],[2,6,4,7,3,5],[6,2,4,7,3,5],[6,4,2,7,3,5],[6,4,7,2,3,5],[6,4,7,3,2,5],[6,4,7,3,5,2],[2,6,4,7,5,3],[6,2,4,7,5,3],[6,4,2,7,5,3],[6,4,7,2,5,3],[6,4,7,5,2,3],[6,4,7,5,3,2]]

def hb4 : Fin 8 → ℕ := ![0,128,264,28,0,0,0,0]
def ha4 : Fin 8 → ℕ := ![0,118,274,28,0,0,0,0]

def block5 : List (List ℕ) := [[2,3,6,7,4,5],[3,2,6,7,4,5],[3,6,2,7,4,5],[3,6,7,2,4,5],[3,6,7,4,2,5],[3,6,7,4,5,2],[2,6,3,7,4,5],[6,2,3,7,4,5],[6,3,2,7,4,5],[6,3,7,2,4,5],[6,3,7,4,2,5],[6,3,7,4,5,2],[2,6,7,3,4,5],[6,2,7,3,4,5],[6,7,2,3,4,5],[6,7,3,2,4,5],[6,7,3,4,2,5],[6,7,3,4,5,2],[2,6,7,4,3,5],[6,2,7,4,3,5],[6,7,2,4,3,5],[6,7,4,2,3,5],[6,7,4,3,2,5],[6,7,4,3,5,2],[2,6,7,4,5,3],[6,2,7,4,5,3],[6,7,2,4,5,3],[6,7,4,2,5,3],[6,7,4,5,2,3],[6,7,4,5,3,2],[2,3,6,7,5,4],[3,2,6,7,5,4],[3,6,2,7,5,4],[3,6,7,2,5,4],[3,6,7,5,2,4],[3,6,7,5,4,2],[2,6,3,7,5,4],[6,2,3,7,5,4],[6,3,2,7,5,4],[6,3,7,2,5,4],[6,3,7,5,2,4],[6,3,7,5,4,2],[2,6,7,3,5,4],[6,2,7,3,5,4],[6,7,2,3,5,4],[6,7,3,2,5,4],[6,7,3,5,2,4],[6,7,3,5,4,2],[2,6,7,5,3,4],[6,2,7,5,3,4],[6,7,2,5,3,4],[6,7,5,2,3,4],[6,7,5,3,2,4],[6,7,5,3,4,2],[2,6,7,5,4,3],[6,2,7,5,4,3],[6,7,2,5,4,3],[6,7,5,2,4,3],[6,7,5,4,2,3],[6,7,5,4,3,2]]

def hb5 : Fin 8 → ℕ := ![0,128,264,28,0,0,0,0]
def ha5 : Fin 8 → ℕ := ![16,182,202,20,0,0,0,0]

def block6 : List (List ℕ) := [[2,3,4,5,7,6],[3,2,4,5,7,6],[3,4,2,5,7,6],[3,4,5,2,7,6],[3,4,5,7,2,6],[3,4,5,7,6,2],[2,4,3,5,7,6],[4,2,3,5,7,6],[4,3,2,5,7,6],[4,3,5,2,7,6],[4,3,5,7,2,6],[4,3,5,7,6,2],[2,4,5,3,7,6],[4,2,5,3,7,6],[4,5,2,3,7,6],[4,5,3,2,7,6],[4,5,3,7,2,6],[4,5,3,7,6,2],[2,4,5,7,3,6],[4,2,5,7,3,6],[4,5,2,7,3,6],[4,5,7,2,3,6],[4,5,7,3,2,6],[4,5,7,3,6,2],[2,4,5,7,6,3],[4,2,5,7,6,3],[4,5,2,7,6,3],[4,5,7,2,6,3],[4,5,7,6,2,3],[4,5,7,6,3,2],[2,3,5,4,7,6],[3,2,5,4,7,6],[3,5,2,4,7,6],[3,5,4,2,7,6],[3,5,4,7,2,6],[3,5,4,7,6,2],[2,5,3,4,7,6],[5,2,3,4,7,6],[5,3,2,4,7,6],[5,3,4,2,7,6],[5,3,4,7,2,6],[5,3,4,7,6,2],[2,5,4,3,7,6],[5,2,4,3,7,6],[5,4,2,3,7,6],[5,4,3,2,7,6],[5,4,3,7,2,6],[5,4,3,7,6,2],[2,5,4,7,3,6],[5,2,4,7,3,6],[5,4,2,7,3,6],[5,4,7,2,3,6],[5,4,7,3,2,6],[5,4,7,3,6,2],[2,5,4,7,6,3],[5,2,4,7,6,3],[5,4,2,7,6,3],[5,4,7,2,6,3],[5,4,7,6,2,3],[5,4,7,6,3,2]]

def hb6 : Fin 8 → ℕ := ![0,128,264,28,0,0,0,0]
def ha6 : Fin 8 → ℕ := ![0,140,256,24,0,0,0,0]

def block7 : List (List ℕ) := [[2,3,5,7,4,6],[3,2,5,7,4,6],[3,5,2,7,4,6],[3,5,7,2,4,6],[3,5,7,4,2,6],[3,5,7,4,6,2],[2,5,3,7,4,6],[5,2,3,7,4,6],[5,3,2,7,4,6],[5,3,7,2,4,6],[5,3,7,4,2,6],[5,3,7,4,6,2],[2,5,7,3,4,6],[5,2,7,3,4,6],[5,7,2,3,4,6],[5,7,3,2,4,6],[5,7,3,4,2,6],[5,7,3,4,6,2],[2,5,7,4,3,6],[5,2,7,4,3,6],[5,7,2,4,3,6],[5,7,4,2,3,6],[5,7,4,3,2,6],[5,7,4,3,6,2],[2,5,7,4,6,3],[5,2,7,4,6,3],[5,7,2,4,6,3],[5,7,4,2,6,3],[5,7,4,6,2,3],[5,7,4,6,3,2],[2,3,5,7,6,4],[3,2,5,7,6,4],[3,5,2,7,6,4],[3,5,7,2,6,4],[3,5,7,6,2,4],[3,5,7,6,4,2],[2,5,3,7,6,4],[5,2,3,7,6,4],[5,3,2,7,6,4],[5,3,7,2,6,4],[5,3,7,6,2,4],[5,3,7,6,4,2],[2,5,7,3,6,4],[5,2,7,3,6,4],[5,7,2,3,6,4],[5,7,3,2,6,4],[5,7,3,6,2,4],[5,7,3,6,4,2],[2,5,7,6,3,4],[5,2,7,6,3,4],[5,7,2,6,3,4],[5,7,6,2,3,4],[5,7,6,3,2,4],[5,7,6,3,4,2],[2,5,7,6,4,3],[5,2,7,6,4,3],[5,7,2,6,4,3],[5,7,6,2,4,3],[5,7,6,4,2,3],[5,7,6,4,3,2]]

def hb7 : Fin 8 → ℕ := ![0,128,264,28,0,0,0,0]
def ha7 : Fin 8 → ℕ := ![0,144,252,24,0,0,0,0]

def block8 : List (List ℕ) := [[2,3,4,7,5,6],[3,2,4,7,5,6],[3,4,2,7,5,6],[3,4,7,2,5,6],[3,4,7,5,2,6],[3,4,7,5,6,2],[2,4,3,7,5,6],[4,2,3,7,5,6],[4,3,2,7,5,6],[4,3,7,2,5,6],[4,3,7,5,2,6],[4,3,7,5,6,2],[2,4,7,3,5,6],[4,2,7,3,5,6],[4,7,2,3,5,6],[4,7,3,2,5,6],[4,7,3,5,2,6],[4,7,3,5,6,2],[2,4,7,5,3,6],[4,2,7,5,3,6],[4,7,2,5,3,6],[4,7,5,2,3,6],[4,7,5,3,2,6],[4,7,5,3,6,2],[2,4,7,5,6,3],[4,2,7,5,6,3],[4,7,2,5,6,3],[4,7,5,2,6,3],[4,7,5,6,2,3],[4,7,5,6,3,2],[2,3,7,4,5,6],[3,2,7,4,5,6],[3,7,2,4,5,6],[3,7,4,2,5,6],[3,7,4,5,2,6],[3,7,4,5,6,2],[2,7,3,4,5,6],[7,2,3,4,5,6],[7,3,2,4,5,6],[7,3,4,2,5,6],[7,3,4,5,2,6],[7,3,4,5,6,2],[2,7,4,3,5,6],[7,2,4,3,5,6],[7,4,2,3,5,6],[7,4,3,2,5,6],[7,4,3,5,2,6],[7,4,3,5,6,2],[2,7,4,5,3,6],[7,2,4,5,3,6],[7,4,2,5,3,6],[7,4,5,2,3,6],[7,4,5,3,2,6],[7,4,5,3,6,2],[2,7,4,5,6,3],[7,2,4,5,6,3],[7,4,2,5,6,3],[7,4,5,2,6,3],[7,4,5,6,2,3],[7,4,5,6,3,2]]

def hb8 : Fin 8 → ℕ := ![8,164,228,20,0,0,0,0]
def ha8 : Fin 8 → ℕ := ![8,170,224,18,0,0,0,0]

def block9 : List (List ℕ) := [[2,3,7,5,4,6],[3,2,7,5,4,6],[3,7,2,5,4,6],[3,7,5,2,4,6],[3,7,5,4,2,6],[3,7,5,4,6,2],[2,7,3,5,4,6],[7,2,3,5,4,6],[7,3,2,5,4,6],[7,3,5,2,4,6],[7,3,5,4,2,6],[7,3,5,4,6,2],[2,7,5,3,4,6],[7,2,5,3,4,6],[7,5,2,3,4,6],[7,5,3,2,4,6],[7,5,3,4,2,6],[7,5,3,4,6,2],[2,7,5,4,3,6],[7,2,5,4,3,6],[7,5,2,4,3,6],[7,5,4,2,3,6],[7,5,4,3,2,6],[7,5,4,3,6,2],[2,7,5,4,6,3],[7,2,5,4,6,3],[7,5,2,4,6,3],[7,5,4,2,6,3],[7,5,4,6,2,3],[7,5,4,6,3,2],[2,3,7,5,6,4],[3,2,7,5,6,4],[3,7,2,5,6,4],[3,7,5,2,6,4],[3,7,5,6,2,4],[3,7,5,6,4,2],[2,7,3,5,6,4],[7,2,3,5,6,4],[7,3,2,5,6,4],[7,3,5,2,6,4],[7,3,5,6,2,4],[7,3,5,6,4,2],[2,7,5,3,6,4],[7,2,5,3,6,4],[7,5,2,3,6,4],[7,5,3,2,6,4],[7,5,3,6,2,4],[7,5,3,6,4,2],[2,7,5,6,3,4],[7,2,5,6,3,4],[7,5,2,6,3,4],[7,5,6,2,3,4],[7,5,6,3,2,4],[7,5,6,3,4,2],[2,7,5,6,4,3],[7,2,5,6,4,3],[7,5,2,6,4,3],[7,5,6,2,4,3],[7,5,6,4,2,3],[7,5,6,4,3,2]]

def hb9 : Fin 8 → ℕ := ![8,164,228,20,0,0,0,0]
def ha9 : Fin 8 → ℕ := ![8,158,232,22,0,0,0,0]

def block10 : List (List ℕ) := [[2,3,4,7,6,5],[3,2,4,7,6,5],[3,4,2,7,6,5],[3,4,7,2,6,5],[3,4,7,6,2,5],[3,4,7,6,5,2],[2,4,3,7,6,5],[4,2,3,7,6,5],[4,3,2,7,6,5],[4,3,7,2,6,5],[4,3,7,6,2,5],[4,3,7,6,5,2],[2,4,7,3,6,5],[4,2,7,3,6,5],[4,7,2,3,6,5],[4,7,3,2,6,5],[4,7,3,6,2,5],[4,7,3,6,5,2],[2,4,7,6,3,5],[4,2,7,6,3,5],[4,7,2,6,3,5],[4,7,6,2,3,5],[4,7,6,3,2,5],[4,7,6,3,5,2],[2,4,7,6,5,3],[4,2,7,6,5,3],[4,7,2,6,5,3],[4,7,6,2,5,3],[4,7,6,5,2,3],[4,7,6,5,3,2],[2,3,7,4,6,5],[3,2,7,4,6,5],[3,7,2,4,6,5],[3,7,4,2,6,5],[3,7,4,6,2,5],[3,7,4,6,5,2],[2,7,3,4,6,5],[7,2,3,4,6,5],[7,3,2,4,6,5],[7,3,4,2,6,5],[7,3,4,6,2,5],[7,3,4,6,5,2],[2,7,4,3,6,5],[7,2,4,3,6,5],[7,4,2,3,6,5],[7,4,3,2,6,5],[7,4,3,6,2,5],[7,4,3,6,5,2],[2,7,4,6,3,5],[7,2,4,6,3,5],[7,4,2,6,3,5],[7,4,6,2,3,5],[7,4,6,3,2,5],[7,4,6,3,5,2],[2,7,4,6,5,3],[7,2,4,6,5,3],[7,4,2,6,5,3],[7,4,6,2,5,3],[7,4,6,5,2,3],[7,4,6,5,3,2]]

def hb10 : Fin 8 → ℕ := ![0,128,264,28,0,0,0,0]
def ha10 : Fin 8 → ℕ := ![0,118,274,28,0,0,0,0]

def block11 : List (List ℕ) := [[2,3,7,6,4,5],[3,2,7,6,4,5],[3,7,2,6,4,5],[3,7,6,2,4,5],[3,7,6,4,2,5],[3,7,6,4,5,2],[2,7,3,6,4,5],[7,2,3,6,4,5],[7,3,2,6,4,5],[7,3,6,2,4,5],[7,3,6,4,2,5],[7,3,6,4,5,2],[2,7,6,3,4,5],[7,2,6,3,4,5],[7,6,2,3,4,5],[7,6,3,2,4,5],[7,6,3,4,2,5],[7,6,3,4,5,2],[2,7,6,4,3,5],[7,2,6,4,3,5],[7,6,2,4,3,5],[7,6,4,2,3,5],[7,6,4,3,2,5],[7,6,4,3,5,2],[2,7,6,4,5,3],[7,2,6,4,5,3],[7,6,2,4,5,3],[7,6,4,2,5,3],[7,6,4,5,2,3],[7,6,4,5,3,2],[2,3,7,6,5,4],[3,2,7,6,5,4],[3,7,2,6,5,4],[3,7,6,2,5,4],[3,7,6,5,2,4],[3,7,6,5,4,2],[2,7,3,6,5,4],[7,2,3,6,5,4],[7,3,2,6,5,4],[7,3,6,2,5,4],[7,3,6,5,2,4],[7,3,6,5,4,2],[2,7,6,3,5,4],[7,2,6,3,5,4],[7,6,2,3,5,4],[7,6,3,2,5,4],[7,6,3,5,2,4],[7,6,3,5,4,2],[2,7,6,5,3,4],[7,2,6,5,3,4],[7,6,2,5,3,4],[7,6,5,2,3,4],[7,6,5,3,2,4],[7,6,5,3,4,2],[2,7,6,5,4,3],[7,2,6,5,4,3],[7,6,2,5,4,3],[7,6,5,2,4,3],[7,6,5,4,2,3],[7,6,5,4,3,2]]

def hb11 : Fin 8 → ℕ := ![16,200,192,12,0,0,0,0]
def ha11 : Fin 8 → ℕ := ![16,182,202,20,0,0,0,0]

def groups : List (List (List ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11]

def expanded (g : List (List ℕ)) : List (List ℕ) := g.flatMap (List.permutations'Aux 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma parent_partition : (List.range' 2 6).permutations' = groups.flatten := by decide

lemma flatMap_partition {α β : Type} (gs : List (List α)) (f : α → List β) :
    gs.flatten.flatMap f = gs.flatMap (fun g => g.flatMap f) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatten_cons,List.flatMap_append,List.flatMap_cons,ih]

lemma source_partition : (List.range' 1 7).permutations' = groups.flatMap expanded := by
  change ((List.range' 2 6).permutations').flatMap (List.permutations'Aux 1) = _
  rw [parent_partition,flatMap_partition]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore0 : ∀ k : Fin 8,
    (expanded block0).countP (fun p => decide ((peaks p).length=k.val)) = hb0 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter0 : ∀ k : Fin 8,
    (expanded block0).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha0 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore1 : ∀ k : Fin 8,
    (expanded block1).countP (fun p => decide ((peaks p).length=k.val)) = hb1 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter1 : ∀ k : Fin 8,
    (expanded block1).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha1 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore2 : ∀ k : Fin 8,
    (expanded block2).countP (fun p => decide ((peaks p).length=k.val)) = hb2 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter2 : ∀ k : Fin 8,
    (expanded block2).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha2 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore3 : ∀ k : Fin 8,
    (expanded block3).countP (fun p => decide ((peaks p).length=k.val)) = hb3 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter3 : ∀ k : Fin 8,
    (expanded block3).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha3 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore4 : ∀ k : Fin 8,
    (expanded block4).countP (fun p => decide ((peaks p).length=k.val)) = hb4 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter4 : ∀ k : Fin 8,
    (expanded block4).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha4 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore5 : ∀ k : Fin 8,
    (expanded block5).countP (fun p => decide ((peaks p).length=k.val)) = hb5 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter5 : ∀ k : Fin 8,
    (expanded block5).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha5 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore6 : ∀ k : Fin 8,
    (expanded block6).countP (fun p => decide ((peaks p).length=k.val)) = hb6 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter6 : ∀ k : Fin 8,
    (expanded block6).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha6 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore7 : ∀ k : Fin 8,
    (expanded block7).countP (fun p => decide ((peaks p).length=k.val)) = hb7 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter7 : ∀ k : Fin 8,
    (expanded block7).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha7 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore8 : ∀ k : Fin 8,
    (expanded block8).countP (fun p => decide ((peaks p).length=k.val)) = hb8 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter8 : ∀ k : Fin 8,
    (expanded block8).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha8 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore9 : ∀ k : Fin 8,
    (expanded block9).countP (fun p => decide ((peaks p).length=k.val)) = hb9 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter9 : ∀ k : Fin 8,
    (expanded block9).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha9 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore10 : ∀ k : Fin 8,
    (expanded block10).countP (fun p => decide ((peaks p).length=k.val)) = hb10 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter10 : ∀ k : Fin 8,
    (expanded block10).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha10 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockBefore11 : ∀ k : Fin 8,
    (expanded block11).countP (fun p => decide ((peaks p).length=k.val)) = hb11 k := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma blockAfter11 : ∀ k : Fin 8,
    (expanded block11).countP (fun p => decide ((peaks (runsort p)).length=k.val)) = ha11 k := by decide

lemma cert7 (k : Fin 8) : agrees 7 k.val := by
  unfold agrees
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  rw [source_partition]
  simp only [groups,List.flatMap_cons,List.flatMap_nil,List.countP_append,List.countP_nil]
  rw [blockBefore0 k,blockBefore1 k,blockBefore2 k,blockBefore3 k,blockBefore4 k,blockBefore5 k,blockBefore6 k,blockBefore7 k,blockBefore8 k,blockBefore9 k,blockBefore10 k,blockBefore11 k,blockAfter0 k,blockAfter1 k,blockAfter2 k,blockAfter3 k,blockAfter4 k,blockAfter5 k,blockAfter6 k,blockAfter7 k,blockAfter8 k,blockAfter9 k,blockAfter10 k,blockAfter11 k]
  fin_cases k <;> decide

lemma certified (n : ℕ) (hn : n≤7) (k : Fin 8) : agrees n k.val := by
  interval_cases n
  · exact cert0 k
  · exact cert1 k
  · exact cert2 k
  · exact cert3 k
  · exact cert4 k
  · exact cert5 k
  · exact cert6 k
  · exact cert7 k

lemma large_count_zero (n k : ℕ) (hn : n≤7) (hk : 7<k) : agrees n k := by
  have hb (p : List ℕ) (hp : p ∈ (List.range' 1 n).permutations') : p.length=n := by
    simpa using (List.mem_permutations'.mp hp).length_eq
  have hleft : ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length=k))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp he
    have he' : (peaks p).length=k := of_decide_eq_true he
    have h := peaks_length p
    rw [hb p hp] at h
    omega
  have hright : ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length=k))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp he
    have he' : (peaks (runsort p)).length=k := of_decide_eq_true he
    have h := peaks_length (runsort p)
    rw [runsort_length,hb p hp] at h
    omega
  unfold agrees
  rw [hleft,hright]

end D8RunSort

theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  by_cases hk : k≤7
  · exact D8RunSort.certified n hn ⟨k,by omega⟩
  · exact D8RunSort.large_count_zero n k hn (by omega)

