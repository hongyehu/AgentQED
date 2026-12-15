"""agentdist: the AgentQED solver, a language-model agent that works out the distance of quantum CSS codes.

Command line:  python3 -m agentdist --help
Python:        from agentdist import solve_code
               summary = solve_code(hx, hz, agent="codex", budget_min=30)
"""


def solve_code(*args, **kwargs):
    """See agentdist.solve.solve_code."""
    from .solve import solve_code as _solve_code
    return _solve_code(*args, **kwargs)
