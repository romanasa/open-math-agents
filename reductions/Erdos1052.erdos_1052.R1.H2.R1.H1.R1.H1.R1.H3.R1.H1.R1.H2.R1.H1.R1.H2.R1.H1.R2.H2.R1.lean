import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2

/-!
The squarefree-index cyclotomic packets and all remaining geometric tower
layers share one ternary budget. This strengthens the separate bound on
multiplicities by charging the entire residual list simultaneously.
The reduction leaves the combined budget and the size of good indices under
that budget as separate obligations.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1

open Finset

/-- Joint budget on squarefree cyclotomic packets and every extra index factor. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    Odd (padicValNat 2 n) →
    let a := padicValNat 2 n
    2 ^ a.primeFactors.card +
      (a / a.primeFactors.prod id).primeFactorsList.length ≤ n.factorization 3

/-- Bound good prime indices subject to the joint budget. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 2 = 1 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91, 94, 95,
        97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → 41 ∣ n → ¬ 13 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 5 ∣ q+1 ∧ ¬ 25 ∣ q+1) →
    (∀ r : ℕ, r.Prime → 5 ≤ r → (padicValNat 2 n).factorization r ≤ 765) →
    (2 ^ (padicValNat 2 n).primeFactors.card +
      (padicValNat 2 n / (padicValNat 2 n).primeFactors.prod id).primeFactorsList.length ≤ 764) →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p % 3 = 1 →
      p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro budget bounded
  obtain ⟨A, cap⟩ := bounded
  refine ⟨A, ?_⟩
  intro n up only3 e odd sieve five seven fortyone thirteen supply mult
  have hb := budget n up only3 (Nat.odd_iff.mpr odd)
  dsimp only at hb
  rw [e] at hb
  exact cap n up only3 e odd sieve five seven fortyone thirteen supply mult hb

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1
