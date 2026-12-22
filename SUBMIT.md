# Preparing a pinned registry entry

Suggested public repository `bocowgill/chess-delayed-information`.
Registry title **Chess under delayed information: sharp opening limits and a nonloss theorem**.
The Comparator configuration is `comparator.json`.

1. Review the [exact Challenge](Challenge.lean), [research note](research-note.md),
   [novelty audit](novelty-audit.md) and [verification report](verification/REPORT.md).
   Confirm the responsible author/maintainer relationship and author review
   for this distinct result before changing the review metadata.
2. Obtain authorization for publishing the curated repository on GitHub.
   Preserve the proof manifest and exclude build caches and private state.
3. Check the current [contribution policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
   [toolchain requirements](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json)
   and [agent protocol](https://submit.palomar-registry.org/llms.txt).
   As checked on 2026-12-21, the minimum is v4.35.0-rc2, and the pinned
   version is v4.35.0. The 707-line Challenge meets the hard size and
   line-count limits. The toolchain falls outside the current guaranteed
   rendering window, with a pinned best-effort renderer available.
   Complete source and resource checks are required.
4. Run Palomar's full sandboxed mechanical preflight on the exact public
   commit and configuration, with the current pinned pipeline and approved
   execution profile. Check its full report before requesting intake.
5. On separate intake authorization, submit the exact repository, full
   commit SHA and Comparator configuration through the documented
   authenticated flow. Record outcomes and preserve the private review.
6. Present the editorial review for the author's registration decision.
   Keep private credentials and private review artifacts out of the
   public repository.

The package is prepared locally. GitHub publication and Palomar intake
remain pending authorization.
