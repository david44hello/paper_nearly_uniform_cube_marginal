/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.Probability.Distributions.Gaussian.Multivariate.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
public import LogConcaveEntropy278.Port.TauCeti.Probability.Moments.Covariance.Basic
public import LogConcaveEntropy278.Port.TauCeti.Analysis.Matrix.EuclideanLin

public section

noncomputable section

open _root_.MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*}

/-- The covariance matrix of a positive-semidefinite multivariate Gaussian is its covariance
parameter. -/
@[simp]
theorem covMatrix_multivariateGaussian [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    covMatrix (multivariateGaussian m S) = S := by
  classical
  ext i j
  simpa only [covMatrix_apply] using covariance_eval_multivariateGaussian hS i j

end TauCeti.Probability
