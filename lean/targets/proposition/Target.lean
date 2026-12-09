import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators

noncomputable def kalmykovKarpReciprocalGammaTerm
    (g : ℕ → ℝ) (x μ : ℝ) (n : ℕ) : ℝ :=
  g n * x ^ n / Real.Gamma (μ + (n : ℝ))

/-- The first sentence of Kalmykov and Karp's Conjecture 1. -/
def wishpool_target_prop : Prop :=
  ∀ g : ℕ → ℝ,
    (∀ n : ℕ, 0 ≤ g n) →
    (∃ n : ℕ, 0 < g n) →
    (∀ N i : ℕ, g N = 0 → g (N + i) = 0) →
    (∀ n : ℕ, g n * g (n + 2) ≤ g (n + 1) ^ 2) →
    ∀ x : ℝ, 0 ≤ x →
      let G : ℝ → ℝ := fun μ => ∑' n : ℕ, kalmykovKarpReciprocalGammaTerm g x μ n
      (∀ μ : ℝ, 0 < μ →
        Summable (kalmykovKarpReciprocalGammaTerm g x μ) ∧ 0 < G μ) ∧
        ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun μ => Real.log (G μ))
