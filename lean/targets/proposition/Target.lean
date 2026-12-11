import Mathlib

open Filter Topology

/-- Cyclic closeness on `ℤ/nℤ` represented by `Fin n` (source §1): cyclic distance
at most one, i.e. equal, consecutive, or the wraparound pair `{0, n-1}`. -/
def cycClose (n : ℕ) (a b : Fin n) : Prop :=
  (a : ℕ) = b ∨ (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a ∨
    ((a : ℕ) + 1 = n ∧ (b : ℕ) = 0) ∨ ((b : ℕ) + 1 = n ∧ (a : ℕ) = 0)

/-- Adjacency in the toroidal king graph `G_n`. -/
def torusAdj (n : ℕ) (p q : Fin n × Fin n) : Prop :=
  p ≠ q ∧ cycClose n p.1 q.1 ∧ cycClose n p.2 q.2

open Classical in
/-- Independent sets of `G_n`. -/
noncomputable def torusIndepSets (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.filter (fun S => ∀ p ∈ S, ∀ q ∈ S, ¬ torusAdj n p q)

/-- `α_n`: degree of `I_n`, i.e. the largest size of an independent set of `G_n`
(the largest `k` with `c_{n,k} > 0`). -/
noncomputable def alpha (n : ℕ) : ℕ := (torusIndepSets n).sup Finset.card

/-- Corollary 6 (A189889: even sizes and leading density). -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 3 ≤ n → (n / 2) ^ 2 ≤ alpha n ∧ alpha n ≤ n ^ 2 / 4) ∧
  (∀ n : ℕ, 4 ≤ n → Even n → 4 * alpha n = n ^ 2) ∧
  Tendsto (fun n : ℕ => (alpha n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4))
