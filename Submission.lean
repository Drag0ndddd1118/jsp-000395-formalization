import FtpEvalBench.E488_refute
import JSP395

namespace Submission

/-- Official MathDB `E488_refute` entry point (`Submission.solution : Problem.Target`). -/
theorem solution : Problem.Target := by
  intro h
  exact JSP395.not_erdos_488 (fun A hA h0 h1 n m hnm hmax => h A hA h0 h1 n m hnm hmax)

end Submission
