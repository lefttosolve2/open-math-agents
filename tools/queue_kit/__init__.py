"""Queue kit: clear the submission queue in one run (docs/queue-kit.md).

export -> snapshot (maintainer) -> answer (allow-listed processor) -> verify -> land -> close (maintainer).
Nothing outside a command's scratch directory changes unless a write flag is given.
"""
__version__ = "0.1.0"
